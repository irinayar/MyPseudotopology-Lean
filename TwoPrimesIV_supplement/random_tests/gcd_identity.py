"""Test g = prod_k gcd(P_k, G_k), and the form counts used with it. Run with python -I.

g   = gcd over i<j of P_i P_j (c_j - c_i), with the differences of c having gcd 1;
G_k = gcd of c_i - c_j over i, j different from k (c not "all but one equal").
"""
import itertools
import random
from fractions import Fraction
from math import gcd


def rank(rows):
    rows = [[Fraction(v) for v in r] for r in rows]
    n = 0
    for col in range(len(rows[0]) if rows else 0):
        piv = next((i for i in range(n, len(rows)) if rows[i][col]), None)
        if piv is None:
            continue
        rows[n], rows[piv] = rows[piv], rows[n]
        for i in range(n + 1, len(rows)):
            f = rows[i][col] / rows[n][col]
            rows[i] = [a - f * b for a, b in zip(rows[i], rows[n])]
        n += 1
    return n


random.seed(5)
done = 0
for s in (3, 4, 5, 6):
    bases = {3: (4, 9, 5), 4: (4, 9, 5, 7), 5: (4, 9, 25, 7, 11), 6: (8, 9, 5, 7, 11, 13)}[s]
    primes = (2, 3, 5, 7, 11, 13, 17)
    for _ in range(30000):
        x = []
        for _i in range(s - 1):
            v = random.randint(-6, 6)
            for _j in range(random.randint(0, 3)):
                v *= random.choice(primes)
            x.append(v)
        d = 0
        for v in x:
            d = gcd(d, v)
        if d == 0:
            continue
        c = [v // d for v in x] + [0]
        if any(len({c[i] for i in range(s) if i != k}) == 1 for k in range(s)):
            continue
        P = [p ** random.randint(1, 4) for p in bases]
        g = 0
        for i, j in itertools.combinations(range(s), 2):
            g = gcd(g, P[i] * P[j] * (c[j] - c[i]))
        prod = 1
        for k in range(s):
            Gk = 0
            for i, j in itertools.combinations([i for i in range(s) if i != k], 2):
                Gk = gcd(Gk, c[i] - c[j])
            prod *= gcd(P[k], Gk)
        assert g == prod, (bases, P, c, g, prod)
        done += 1
    # the difference forms off k have rank s-2 on the x-space, with kernel the line E_k
    unit = lambda i: [int(j == i) for j in range(s - 1)]
    lines = [unit(i) for i in range(s - 1)] + [[-1] * (s - 1)]
    coord = lambda i: unit(i) if i < s - 1 else [0] * (s - 1)
    for k in range(s):
        forms = [[a - b for a, b in zip(coord(i), coord(j))]
                 for i, j in itertools.combinations([i for i in range(s) if i != k], 2)]
        assert rank(forms) == s - 2
        assert all(sum(a * b for a, b in zip(f, lines[k])) == 0 for f in forms)
    for sub in itertools.combinations(lines, s - 1):
        assert rank(list(sub)) == s - 1
print("cases", done, "| g equals the product of gcd(P_k, G_k); ranks and lines as used")
