"""Numerical sanity check of Theorem 2 of Beukers (Acta Arith. 38, p. 395): for D = 2^k - 1 (k >= 4), D = 7, D = 23 the positive solutions
(x, n) of x^2 + D = 2^n with n <= NMAX.  Expected: (c) (1,k), (2^(k-1)-1, 2k-2); (a) D=7: (1,3),(3,4),(5,5),(11,7),(181,15); (b) D=23: (3,5),(45,11).
Usage: python -I beukers_thm2_check.py NMAX"""
import sys
from math import isqrt
NMAX = int(sys.argv[1])
def sols(D):
    out = []
    for n in range(1, NMAX + 1):
        v = (1 << n) - D
        if v > 0:
            x = isqrt(v)
            if x * x == v: out.append((x, n))
    return out
ok = True
for D, exp in ((7, [(1, 3), (3, 4), (5, 5), (11, 7), (181, 15)]), (23, [(3, 5), (45, 11)])):
    s = sols(D); print("D =", D, s, "as expected" if s == exp else "DIFFERENT"); ok &= (s == exp)
for k in range(4, 201):
    s = sols((1 << k) - 1); exp = [(1, k), ((1 << (k - 1)) - 1, 2 * k - 2)]
    if s != exp: print("k =", k, "DIFFERENT", s); ok = False
print("D = 2^k - 1 for k = 4..200 and n <=", NMAX, ":", "all as in Theorem 2(c)" if ok else "see above")
