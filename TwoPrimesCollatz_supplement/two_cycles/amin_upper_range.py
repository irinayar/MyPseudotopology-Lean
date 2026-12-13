"""Test of the random-interval model above the proved range (x >= sqrt(ln 2)): for the integers q in [2^k, 2^(k+1)) compute A^T(q) and A^U(q) (least denominator of a rational in the
window, exact integer powers, loops cut at A <= XMAX sqrt(q)) and count q with A(q) <= x sqrt(q) for several x; compare with the model F(x) Q, F(x) = 1 - G_infty(x^2 / ln 2)
(amin_scaling_limit.py), and with the closed form 3 x^2 Q / (pi^2 ln 2) which holds only for x < sqrt(ln 2).  All integers q (parity plays no role).
Usage: python -I amin_upper_range.py K_MIN K_MAX XMAX X [X ...]"""
import sys, math
def A_T(q, cap):
    p = 1; p1 = 1
    for A in range(1, cap + 1):
        p *= q; p1 *= q + 1
        if (1 << p.bit_length()) <= p1: return A
    return None
def A_U(q, cap):
    p = 1; p0 = 1
    for A in range(1, cap + 1):
        p *= q; p0 *= q - 1
        if (1 << (p0 - 1).bit_length()) < p: return A
    return None
def G(t, n=200000):
    s = 0.0; h = 1.0 / n
    for i in range(n):
        b = (i + 0.5) * h
        dmax = min(1.0, 1.0 / (t * b)); lo = 1.0 - b
        if dmax > lo: s += ((1.0 / b) * math.log(dmax / lo) - t * (dmax - lo)) * h
    return 6 / math.pi ** 2 * s
k0, k1, xmax = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]); xs = [float(v) for v in sys.argv[4:]]
F = {x: 1 - G(x * x / math.log(2)) for x in xs}
print("model F(x) = 1 - G_infty(x^2/ln 2):  " + "  ".join("x=%.2f: %.5f" % (x, F[x]) for x in xs))
for k in range(k0, k1 + 1):
    Q = 1 << k
    cnt = {"T": {x: 0 for x in xs}, "U": {x: 0 for x in xs}}
    for q in range(Q, 2 * Q):
        cap = int(xmax * math.sqrt(q))
        for kind, f in (("T", A_T), ("U", A_U)):
            a = f(q, cap)
            if a is not None:
                r = a / math.sqrt(q)
                for x in xs:
                    if r <= x: cnt[kind][x] += 1
    for kind in ("T", "U"):
        print("Q = 2^%d  %s:  " % (k, kind) + "  ".join("x=%.2f %d (model %.1f, %+.1f)" % (x, cnt[kind][x], F[x] * Q, cnt[kind][x] - F[x] * Q) for x in xs))
