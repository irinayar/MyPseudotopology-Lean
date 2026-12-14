"""Exact count N^T(x, Q) of the integers q in [Q, 2Q) with A^T(q) <= x sqrt(q), for every x (also above sqrt(ln 2)), by enumerating the reduced fractions p/s (s >= 2) with
q = floor(2^(p/s)) in the octave and s <= x sqrt(q), and counting the DISTINCT q (a window holds the fractions with the same q): N = #distinct q, n = #fractions, n - N = the number of
'collisions'.  Compared with the model F(x) Q (F = 1 - G_infty(x^2/ln 2), amin_scaling_limit_gl.py in the same folder) and the closed form C1 Q = 3 x^2 Q/(pi^2 ln 2); the model predicts
n - N close to E(t) Q with E = C1 - F (the departure of the model, tau^3/pi^2 near sqrt(ln 2)).  Fractions with s = 1 are not counted (O(1)).
Usage: python -I amin_collisions.py KMIN KMAX X [X ...]"""
import sys, math
from math import gcd
sys.path.insert(0, ".")
from amin_scaling_limit_gl import F
def floor_pow2(p, s):
    v = 2.0 ** (p / s); q = int(v)
    if min(v - q, q + 1 - v) < 1e-6:
        while q ** s > (1 << p): q -= 1
        while (q + 1) ** s <= (1 << p): q += 1
    return q
kmin, kmax = int(sys.argv[1]), int(sys.argv[2]); xs = [float(v) for v in sys.argv[3:]]
for k in range(kmin, kmax + 1):
    Q = 1 << k
    for x in xs:
        seen = set(); n = 0
        smax = int(x * math.sqrt(2 * Q)) + 1
        for s in range(2, smax + 1):
            lo = s * k
            for p in range(lo, lo + s):
                if gcd(p, s) != 1: continue
                q = floor_pow2(p, s)
                if q < Q or q >= 2 * Q: continue
                if s <= x * math.sqrt(q):
                    n += 1; seen.add(q)
        N = len(seen); C1 = 3 * x * x / (math.pi ** 2 * math.log(2)); Fx = F(x)
        print("k = %2d  x = %.2f  n = %8d  N = %8d  n - N = %7d   model: F Q = %10.1f  (N - F Q = %+8.1f)   E Q = %8.1f  (n - N - E Q = %+7.1f)" % (k, x, n, N, n - N, Fx * Q, N - Fx * Q, (C1 - Fx) * Q, (n - N) - (C1 - Fx) * Q), flush=True)
