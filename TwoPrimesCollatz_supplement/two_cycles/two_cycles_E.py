"""Independent replay of the cycles with two odd elements, by the equation of the TwoPrimesCollatz draft:
   2-cycle (s, r) of T_q (eps = +1) or U_q (eps = -1), halvings a (s -> r) and b (r -> s):
        2^a r - q s = eps,  2^b s - q r = eps   =>   2^a r^2 - 2^b s^2 = eps (r - s),  r (2^a r - eps) = s (2^b s - eps).
   For fixed (a, b) put L = a + b, d = 2^L - eps... : eliminating s gives (2^L - q^2) r = eps (2^b + q), i.e. r = (2^b + q) / |2^L - q^2| for T_q
   (2^L > q^2) and r = (2^b + q) / (q^2 - 2^L) for U_q (2^L < q^2); r >= 1 gives d <= 2^b + q, which confines q to a window below (T)
   or above (U) 2^(L/2).  For every (a, b), a < b, a + b <= LMAX and every q in the window (odd, >= 3), r and s = (2^a r - eps)/q are computed and the pair is
   accepted if both are odd positive integers and the map reproduces them with exactly a and b halvings.  No use is made of 'L odd' or 'q = isqrt'.
Usage: python -I two_cycles_E.py LMAX
"""
import sys
from math import isqrt


def step(q, n, eps):
    x = q * n + eps
    v = (x & -x).bit_length() - 1
    return x >> v, v


LMAX = int(sys.argv[1])
found = []
windows = 0
for eps, name in ((1, "T"), (-1, "U")):
    for a in range(1, LMAX // 2 + 1):
        for b in range(a + 1, LMAX - a + 1):
            L = a + b
            N = 1 << L
            r0 = isqrt(N)
            if eps == 1:
                lo = max(3, isqrt(max(0, N - (1 << b) - r0 - 2)) - 1)
                hi = r0 + 1
            else:
                lo = max(3, r0)
                hi = isqrt(N + (1 << b) + r0 + (1 << ((b - a) // 2 + 2))) + 3
            for q in range(lo, hi + 1):
                if q % 2 == 0:
                    continue
                d = N - q * q if eps == 1 else q * q - N
                if d <= 0:
                    continue
                windows += 1
                num = (1 << b) + q
                if num % d:
                    continue
                r = num // d
                t = (1 << a) * r - eps
                if t <= 0 or t % q:
                    continue
                s = t // q
                if s % 2 == 0 or r % 2 == 0 or s == r:
                    continue
                if step(q, s, eps) == (r, a) and step(q, r, eps) == (s, b):
                    found.append((name, q, s, r, a, b, L, d))
print("LMAX", LMAX, " (q, a, b) triples examined:", windows)
for f in found:
    print("  %s_%d: cycle (%d, %d), halvings (%d, %d), L = %d, d = %d" % (f[0], f[1], f[2], f[3], f[4], f[5], f[6], f[7]))
print("cycles found:", len(found))
