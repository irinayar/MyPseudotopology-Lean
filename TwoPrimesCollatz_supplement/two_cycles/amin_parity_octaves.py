"""Parity of the windows of the lower tail: for the octave [2^k, 2^(k+1)) and x < sqrt(ln 2) the integers q with A^T(q) <= x sqrt(q) correspond one-to-one to the reduced fractions
p/s (s >= 2) with q = floor(2^(p/s)) in the octave and s <= x sqrt(q) (Proposition of the draft).  This program enumerates these fractions directly (q from a float, confirmed by exact
integer powers whenever the float is within 1e-6 of an integer), counts them (n) and the odd q among them (odd), and prints Z = (odd - n/2) / (sqrt(n)/2), the deviation of the
number of odd q from half in binomial standard deviations (T_q; for U_q the odd count is n - odd, up to the boundary terms).  Usage: python -I amin_parity_octaves.py KMIN KMAX X [X ...]"""
import sys, math
from math import gcd
def floor_pow2(p, s):
    """floor(2^(p/s)) for s >= 2 (2^(p/s) irrational)"""
    v = 2.0 ** (p / s); q = int(v)
    if min(v - q, q + 1 - v) < 1e-6 * max(1.0, 1.0):
        while q ** s > (1 << p): q -= 1
        while (q + 1) ** s <= (1 << p): q += 1
    return q
kmin, kmax = int(sys.argv[1]), int(sys.argv[2]); xs = [float(v) for v in sys.argv[3:]]
for x in xs:
    c = 3 * x * x / (math.pi ** 2 * math.log(2))
    for k in range(kmin, kmax + 1):
        Q = 1 << k; n = odd = 0
        smax = int(x * math.sqrt(2 * Q)) + 1
        for s in range(2, smax + 1):
            lo = s * k
            for p in range(lo, lo + s):
                if gcd(p, s) != 1: continue
                q = floor_pow2(p, s)
                if q < Q or q >= 2 * Q: continue
                if s <= x * math.sqrt(q):
                    n += 1; odd += q & 1
        z = (odd - n / 2) / (math.sqrt(n) / 2)
        print("x = %.4f  k = %2d  n = %7d (formula %.1f)  odd(T) = %7d  odd - n/2 = %+8.1f  Z = %+5.2f" % (x, k, n, c * Q, odd, odd - n / 2, z))
