# lowertail_recheck.py (Sunday 2026-12-13, Phoenix) - independent recomputation of
# Table "lower tail" of TwoPrimesCollatz (Proposition prop:lowertail).
# Method (different from the originator's fraction enumeration): for every q in [Q,2Q)
# scan the denominators s = 1,2,... and test whether the window contains p/s:
#   T: q^s < 2^p <= (q+1)^s for p = floor(s log2 q)+1 ;  U: (q-1)^s <= 2^p < q^s for p = ceil(s log2(q-1)).
# Floats decide when the margin exceeds 1e-7; otherwise exact integers.
import math, sys, time
t0 = time.time()
out = []
def P(*a):
    s = ' '.join(str(x) for x in a); out.append(s); print(s)
exact_calls = 0
def least_den(q, kind, smax):
    """least s<=smax with a fraction p/s in the window of q, else None (pure Python)."""
    global exact_calls
    lo = math.log2(q) if kind == 'T' else math.log2(q - 1)
    hi = math.log2(q + 1) if kind == 'T' else math.log2(q)
    for s in range(1, smax + 1):
        a = s * lo; b = s * hi
        fa = math.floor(a)
        p = fa + 1 if kind == 'T' else math.ceil(a)
        if abs(p - b) < 1e-7 or abs(a - round(a)) < 1e-7:
            exact_calls += 1
            if kind == 'T':
                A = q ** s; B = (q + 1) ** s; pp = A.bit_length(); ok = (1 << pp) <= B
            else:
                A = (q - 1) ** s; B = q ** s; pp = (A - 1).bit_length(); ok = (1 << pp) < B
        else:
            ok = (p <= b) if kind == 'T' else (p < b)
        if ok:
            return s
    return None

xs = [0.4784, 0.7550, 0.8300, 0.9000]
P("Q        x      formula     T exact   U exact   oddT+oddU")
for k in (14, 15, 16):
    Q = 2 ** k
    res = {}
    for kind in ('T', 'U'):
        res[kind] = [least_den(q, kind, int(0.9 * math.sqrt(q)) + 1) for q in range(Q, 2 * Q)]
    for x in xs:
        cT = cU = co = 0
        for i, q in enumerate(range(Q, 2 * Q)):
            bd = x * math.sqrt(q)
            t = res['T'][i] is not None and res['T'][i] <= bd
            u = res['U'][i] is not None and res['U'][i] <= bd
            cT += t; cU += u
            if q % 2: co += t + u
        f = 3 * x * x * Q / (math.pi ** 2 * math.log(2))
        P(f"2^{k}  {x:.4f}  {f:10.1f}  {cT:8d}  {cU:8d}  {co:8d}")
P(f"   (exact integer decisions: {exact_calls})")
for p in (0.10, 0.25):
    P(f"quantile p={p}: sqrt(pi^2 ln2 p/3) = {math.sqrt(math.pi**2*math.log(2)*p/3):.5f}")
P(f"3/pi^2 = {3/math.pi**2:.6f}, sqrt(ln2) = {math.sqrt(math.log(2)):.6f}")
P(f"done in {time.time()-t0:.1f} s")
open(sys.argv[1] if len(sys.argv) > 1 else 'lowertail_recheck_out.txt', 'w').write('\n'.join(out) + '\n')
