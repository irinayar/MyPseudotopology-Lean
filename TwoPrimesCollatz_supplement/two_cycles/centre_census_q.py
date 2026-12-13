# centre_census_q.py (Sunday 2026-12-13, Phoenix)
# The common centre for the maps qx+1 (q odd): S_q(n)=n/2 (n even), (qn+1)/2 (n odd).
# (1) checks of the centre theorem for q in {3,5,7,9,181}: class = x mod 2^L, endpoint = x mod q^A,
#     homothety S_q^L(n) - x = (q^A/2^L)(n - x);
# (2) census: for every odd q <= 999 and every parity word of length L <= 15 with A >= 1,
#     the integer centres x_W = U_W/(2^L - q^A).  Odd positive x = odd elements of cycles of T_q,
#     odd negative x = (minus) odd elements of cycles of U_q.  Compared with the list of TwoPrimesCollatz.
from fractions import Fraction
import sys, time
t0 = time.time(); out = []
def P(*a):
    s = ' '.join(str(x) for x in a); out.append(s); print(s)

def S(q, n): return n // 2 if n % 2 == 0 else (q * n + 1) // 2
def word(q, n, L):
    w = []
    for _ in range(L): w.append(n % 2); n = S(q, n)
    return w
def UA(q, w):
    U = 0; A = 0
    for i, e in enumerate(w):
        if e: U = q * U + 2 ** i; A += 1
    return U, A

# ---- (1) ----
fails = 0; cases = 0
for q in (3, 5, 7, 9, 181):
    for L in range(1, 11):
        for r in range(2 ** L):
            w = word(q, r, L); U, A = UA(q, w)
            if 2 ** L == q ** A: continue
            x = Fraction(U, 2 ** L - q ** A)
            if (x.numerator * pow(x.denominator, -1, 2 ** L)) % 2 ** L != r: fails += 1
            y0 = r
            for _ in range(L): y0 = S(q, y0)
            if A and (x.numerator * pow(x.denominator, -1, q ** A) - y0) % q ** A: fails += 1
            for h in (0, 1, 5):
                n = r + 2 ** L * h; y = n
                for _ in range(L): y = S(q, y)
                if Fraction(y) - x != Fraction(q ** A, 2 ** L) * (n - x): fails += 1
                cases += 1
P(f"[1] centre theorem for S_q, q in {{3,5,7,9,181}}, all classes L<=10, h in {{0,1,5}}: {cases} cases, failures {fails}")

# ---- (2) census ----
LMAX = 15
found = {}
for q in range(3, 1000, 2):
    # words built letter by letter: list of (U, A, firstletter) for each word of length L
    layer = [(0, 0, None)]
    for L in range(1, LMAX + 1):
        new = []
        for U, A, f in layer:
            new.append((U, A, 0 if f is None else f))
            new.append((q * U + 2 ** (L - 1), A + 1, 1 if f is None else f))
        layer = new
        p2 = 2 ** L
        for U, A, f in layer:
            if A == 0 or f != 1: continue          # odd starting point
            d = p2 - q ** A
            if U % d == 0:
                x = U // d
                found.setdefault(q, set()).add(x)
P(f"[2] census of integer centres, odd q<=999, words of length L<=15 starting with 1 (odd elements):")
for q in sorted(found):
    pos = sorted(x for x in found[q] if x > 0); neg = sorted(-x for x in found[q] if x < 0)
    P(f"   q={q}: T_q odd cycle elements {pos}   U_q odd cycle elements {neg}")
P(f"done in {time.time()-t0:.1f} s")
open(sys.argv[1] if len(sys.argv) > 1 else 'centre_census_q_out.txt', 'w').write('\n'.join(out) + '\n')
