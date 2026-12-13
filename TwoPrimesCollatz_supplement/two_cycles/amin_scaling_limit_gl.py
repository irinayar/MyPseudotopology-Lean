"""Accurate evaluation of the model distribution function F(x) = 1 - G_infty(x^2/ln 2) of A_min/sqrt(q) (Lemma on the random closed interval, scaling limit):
G_infty(t) = (6/pi^2) Int_0^1 [ (1/b) ln(dmax/(1-b)) - t (dmax - (1-b)) ]_+ db,  dmax = min(1, 1/(t b)),
by composite Gauss-Legendre quadrature (20 nodes) on pieces cut at the kink b = 1/t, at the roots of t b (1-b) = 1 (t > 4), and graded geometrically towards the
logarithmic singularity at b = 1 (pieces [1 - 2^-j, 1 - 2^-(j+1)]); the quadrature error is about 1e-11 (the last piece [1 - 2^-45, 1] is cut off).  Also prints the closed form 1 - 3t/pi^2 for t <= 1 as a check
and the model values F(x) 2^k used in the table of the draft.   Usage: python -I amin_scaling_limit_gl.py"""
import math
def gl_nodes(n):
    xs, ws = [], []
    for i in range(1, n + 1):
        x = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for k in range(2, n + 1): p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp; x -= dx
            if abs(dx) < 1e-16: break
        xs.append(x); ws.append(2 / ((1 - x * x) * dp * dp))
    return xs, ws
XS, WS = gl_nodes(20)
def G(t):
    def f(b):
        if b >= 1.0: return 0.0
        dmax = min(1.0, 1.0 / (t * b)); lo = 1.0 - b
        if dmax <= lo: return 0.0          # no pair (beta, delta) with beta + delta > 1 and beta delta < 1/t on this fibre
        return (1 / b) * math.log(dmax / lo) - t * (dmax - lo)
    cuts = {0.0, 1.0}
    if t > 1: cuts.add(1 / t)
    if t > 4: d = math.sqrt(1 - 4 / t); cuts.update(((1 - d) / 2, (1 + d) / 2))
    cuts.update(1 - 2.0 ** (-j) for j in range(1, 46))
    cuts = sorted(c for c in cuts if 0 <= c <= 1)
    s = 0.0
    for a, b in zip(cuts, cuts[1:]):
        m, h = (a + b) / 2, (b - a) / 2
        s += h * sum(w * f(m + h * x) for x, w in zip(XS, WS))
    return 6 / math.pi ** 2 * s
F = lambda x: 1 - G(x * x / math.log(2))
if __name__ == "__main__":
    print("check t = 0.5: G = %.12f, 1 - 3t/pi^2 = %.12f" % (G(0.5), 1 - 1.5 / math.pi ** 2))
    print("check t = 1:   G = %.12f, 1 - 3/pi^2 = %.12f" % (G(1.0), 1 - 3 / math.pi ** 2))
    for x in (0.9, 1.0, 1.25, 1.5, 2.0):
        print("x = %.2f  F = %.10f   F*2^17 = %.4f" % (x, F(x), F(x) * 2 ** 17))
    for p in (0.10, 0.25, 0.50, 0.75, 0.90):
        lo, hi = 0.05, 6.0
        for _ in range(60):
            mid = (lo + hi) / 2
            if F(mid) < p: lo = mid
            else: hi = mid
        print("model quantile %.2f: %.6f" % (p, (lo + hi) / 2))
