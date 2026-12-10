"""All cycles with two odd elements of T_q and U_q for ALL odd q and ALL lengths, with b - a = c <= CMAX (c odd), given the bounds on L = a + b
from Beukers, 'On the generalized Ramanujan-Nagell equation I', Acta Arith. 38 (1980/81), Corollaries 1 and 2, as quoted in ChatGPT's report of
10 December 2026 (not re-read here): with d = |2^L - q^2|, d | 2^c - 1 (proved in the draft), so d < 2^c and
    L < 18 + 2 log2 d   when d < 2^96  (so for c <= 95),      L < 435 + 10 log2 d   always.
For every odd c <= CMAX and every odd L with c + 2 <= L <= bound: a = (L - c)/2, b = a + c; the odd q of the strict window
(T_q: q^2 < 2^L < (q+1)^2, so q = isqrt(2^L); U_q: (q-1)^2 < 2^L < q^2, so q = isqrt(2^L) + 1) is examined, d = |2^L - q^2|;
survivors of d | 2^c - 1 get s = (q + 2^a)/d, r = (q + 2^b)/d and are verified by running the map.
Usage: python -I gaps_to_255.py CMAX
"""
import sys
from math import isqrt


def step(q, n, eps):
    x = q * n + eps
    v = (x & -x).bit_length() - 1
    return x >> v, v


CMAX = int(sys.argv[1])
cands = 0
cands_all = 0
surv = []
cycles = []
for c in range(1, CMAX + 1, 2):
    M = (1 << c) - 1
    if c <= 95:
        Lmax = 18 + 2 * c          # strict: L < 18 + 2c
    else:
        Lmax = 435 + 10 * c
    for L in range(c + 2, Lmax, 2):   # odd L (c odd): L = 2a + c, a >= 1; strictly below the bound
        a = (L - c) // 2
        b = a + c
        N = 1 << L
        r0 = isqrt(N)
        for eps in (1, -1):
            q = r0 if eps == 1 else r0 + 1
            cands_all += 1
            if q < 3 or q % 2 == 0:
                continue
            cands += 1
            d = eps * (N - q * q)
            if d < 1 or M % d:
                continue
            surv.append((eps, q if q.bit_length() < 60 else None, c, L, d))
            if (q + (1 << a)) % d or (q + (1 << b)) % d:
                continue
            s = (q + (1 << a)) // d
            r = (q + (1 << b)) // d
            if s % 2 == 1 and r % 2 == 1 and s != r and step(q, s, eps) == (r, a) and step(q, r, eps) == (s, b):
                cycles.append((eps, q, s, r, a, b, c, d))
print("CMAX", CMAX, ": (c, L, sign) triples:", cands_all, "; with q odd and >= 3:", cands, "; survivors of d | 2^c - 1:", len(surv))
for x in surv:
    print("  survivor (sign, q, c, L, d):", x)
print("cycles:", len(cycles))
for x in cycles:
    print("  sign %+d q=%d s=%d r=%d a=%d b=%d c=%d d=%d" % x)
