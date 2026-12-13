"""Is the variance of the parity of floor(2^(p/s)) inflated by correlation between a fraction p/s and its conjugate p'/s, p' = (2k+1) s - p (so that 2^(p/s) 2^(p'/s) = 2^(2k+1), both in
the octave k)?  For the lower-tail fractions of the octave k (s <= x sqrt(q), x < sqrt(ln 2)) the program counts the pairs of lower-tail fractions {p/s, p'/s} and the number with
equal parity of the two floors; rho = (equal - different)/pairs is the correlation of the two parities (0 for independent parities).  Usage: python -I amin_parity_pairs.py KMIN KMAX X"""
import sys, math
from math import gcd
def fl(p, s):
    v = 2.0 ** (p / s); q = int(v)
    if min(v - q, q + 1 - v) < 1e-6:
        while q ** s > (1 << p): q -= 1
        while (q + 1) ** s <= (1 << p): q += 1
    return q
kmin, kmax, x = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
for k in range(kmin, kmax + 1):
    Q = 1 << k; pairs = eq = single = 0
    for s in range(2, int(x * math.sqrt(2 * Q)) + 2):
        for p in range(s * k + 1, s * (k + 1)):
            pp = (2 * k + 1) * s - p
            if p >= pp or gcd(p, s) != 1: continue          # each unordered pair once (p < p'); p = p' only if s = 2
            q1, q2 = fl(p, s), fl(pp, s)
            c1 = Q <= q1 < 2 * Q and s <= x * math.sqrt(q1); c2 = Q <= q2 < 2 * Q and s <= x * math.sqrt(q2)
            if c1 and c2:
                pairs += 1; eq += ((q1 ^ q2) & 1) == 0
            elif c1 or c2: single += 1
    rho = (2 * eq - pairs) / pairs if pairs else float("nan")
    print("x = %.4f  k = %2d  pairs %6d  single %4d  equal parity %6d  rho = %+.3f" % (x, k, pairs, single, eq, rho))
