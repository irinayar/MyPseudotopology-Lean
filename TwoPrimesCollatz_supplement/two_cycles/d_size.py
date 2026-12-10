"""For odd L, q = isqrt(2^L) (T_q) and isqrt(2^L)+1 (U_q): the size of d = |2^L - q^2| relative to 2^(L/2).
Beukers' Theorem 1 gives d > 2^(0.1 L - 44); here the actual minimum of log2(d) - L/2 over the range (a measure of how well
2^(L/2) = 2^((L-1)/2) sqrt(2) is approximated by integers).  Usage: python -I d_size.py L0"""
import sys
from math import isqrt, log2
L0 = int(sys.argv[1])
best = []
for L in range(3, L0 + 1, 2):
    N = 1 << L
    s = isqrt(N)
    for eps, q in ((1, s), (-1, s + 1)):
        d = eps * (N - q * q)
        if d < 1: continue
        r = d.bit_length() - L / 2          # log2(d) - L/2 within 1
        best.append((r, L, eps, d.bit_length()))
best.sort()
print("range L <=", L0, "; ", len(best), "values; smallest (bits(d) - L/2, L, sign, bits(d)):")
for b in best[:12]: print("  ", b)
print("min over L of bits(d) - 0.1 L:", min(b[3] - 0.1 * b[1] for b in best))
