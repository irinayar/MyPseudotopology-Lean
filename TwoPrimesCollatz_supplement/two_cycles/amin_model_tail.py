"""Tail test of the random-interval model (amin_random_model.py): expected number of odd q in [100, 20001] with A_min > c q, i.e. the sum over q of G(floor(c q), l_q),
against the exact count from the exact A_min file.  G(N, l) = sum over coprime (b, d), b, d <= N, b + d > N of max(0, 1/(bd) - l); only pairs with b d < 1/l contribute.
Usage: python -I amin_model_tail.py FILE"""
import re, sys, math
from math import gcd
data = {}
for l in open(sys.argv[1]).read().splitlines()[1:]:
    q, aT, LT, aU, LU = map(int, re.match(r"(\d+) \((\d+), (\d+)\) \| \((\d+), (\d+)\)", l).groups()); data[q] = (aT, aU)
def G(N, l):
    s = 0.0
    inv = 1.0 / l
    for b in range(1, N + 1):
        dlo = max(1, N + 1 - b)
        dhi = min(N, int(inv / b))
        for d in range(dlo, dhi + 1):
            if gcd(b, d) == 1:
                v = 1.0 / (b * d) - l
                if v > 0: s += v
    return s
for c in (0.10, 0.15, 0.20):
    for kind, idx in (("T", 0), ("U", 1)):
        exp = 0.0; obs = 0
        for q in data:
            if q < 100: continue
            N = int(c * q)
            l = math.log2(1 + 1.0 / q) if kind == "T" else math.log2(q / (q - 1.0))
            exp += G(N, l)
            if data[q][idx] > N: obs += 1
        print("c = %.2f  %s: model expected %.1f   exact count %d" % (c, kind, exp, obs))
