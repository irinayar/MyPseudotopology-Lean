"""Random tests of the steps used for one relation with several bases. Run with python -I.

c: primitive, sum zero. J: a smallest zero-sum set of non-zero entries. P_i pairwise coprime.
lam: the least multiplier with P_i | lam*c_i for every i. Tested:
  prod_J P_i <= lam * prod_J gcd(P_i, c_i);  prod_J gcd(P_i, g') <= g';
  for |J| = 2 the product of the gcds is at most M;  the exponent inequalities used.
"""
import itertools
import random
from fractions import Fraction
from math import gcd

random.seed(3)
done = {2: 0, 3: 0}
for s in (3, 4, 5, 6):
    bases = {3: (2, 3, 5), 4: (4, 9, 5, 7), 5: (2, 3, 5, 7, 11), 6: (8, 9, 5, 7, 11, 13)}[s]
    for _ in range(20000):
        c = [random.choice((0, 1, -1, 2, 3, 6, -12, 35, random.randint(-60, 60))) for _ in range(s - 1)]
        c.append(-sum(c))
        d = 0
        for v in c:
            d = gcd(d, v)
        if d == 0:
            continue
        c = [v // d for v in c]
        support = [i for i in range(s) if c[i]]
        J = next(J for m in range(2, len(support) + 1) for J in itertools.combinations(support, m)
                 if sum(c[i] for i in J) == 0)
        P = [p ** random.randint(1, 5) for p in bases]
        lam = 1
        for i in range(s):
            need = P[i] // gcd(P[i], c[i]) if c[i] else P[i]
            lam = lam * need // gcd(lam, need)
        prodP = prodg = prodgp = 1
        gp = 0
        for i in J:
            gp = gcd(gp, c[i])
        M = max(abs(c[i]) for i in J)
        for i in J:
            prodP *= P[i]
            prodg *= gcd(P[i], c[i])
            prodgp *= gcd(P[i], gp)
        assert prodP <= lam * prodg, (c, P, J)
        assert prodgp <= gp
        if len(J) == 2:
            assert prodg <= M, (c, P, J, prodg, M)
            done[2] += 1
        else:
            done[3] += 1
for s in range(3, 40):
    for m in range(2, s + 1):
        assert Fraction((m - 2) * s, m * (s - 1) - s) <= 1
        if m >= 3:
            assert Fraction((m - 1) * s, m * (s - 1) - s) <= Fraction(2 * s, 2 * s - 3)
    if s >= 4:
        assert Fraction(2 * s, 2 * s - 3) <= Fraction(8, 5)
print("cases with |J| = 2:", done[2], "| with |J| >= 3:", done[3], "| all assertions passed")
