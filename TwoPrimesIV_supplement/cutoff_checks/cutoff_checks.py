"""For the primes 2 and 3 and x = 3: levels r = floor(sqrt(3/ln 2) ln D), s = floor(sqrt(3/ln 3) ln D),
all digits with J >= 1 up to those levels, N = 2J+1, u = 3^(s^2). Test u^20 > D^h (prod N)^20, which
forces rho > D^(1/20) for every non-singular congruence matrix with column sums at most rho N_j.

Usage: python -I cutoff_checks.py"""
import math
from decimal import Decimal, getcontext

getcontext().prec = 80
ln2, ln3 = Decimal(2).ln(), Decimal(3).ln()
for e in (2, 5, 10, 20):
    D = 10 ** e
    lnD = Decimal(D).ln()
    exact = [(Decimal(3) / a).sqrt() * lnD for a in (ln2, ln3)]
    r, s = (int(v) for v in exact)
    margin = min(min(v - int(v), int(v) + 1 - v) for v in exact)
    N = []
    for p, top in ((2, r), (3, s)):
        for n in range(1, top + 1):
            J = p ** (2 * n - 1) // D
            if J:
                N.append(2 * J + 1)
    u, h, product = 3 ** (s * s), len(N), math.prod(N)
    print("D = 10^%d  r = %d  s = %d  h = %d  margin of floors %.3g  u^20 > D^h (prod N)^20: %s"
          % (e, r, s, h, margin, u ** 20 > D ** h * product ** 20))
