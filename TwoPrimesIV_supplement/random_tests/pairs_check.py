"""Test: for s >= 4 and c not 'all but one equal', two disjoint pairs exist and g divides their lcm."""
import itertools
import random
from math import gcd

random.seed(11)
done = 0
for s in (4, 5, 6, 7):
    bases = {4: (2, 3, 5, 7), 5: (4, 9, 5, 7, 11), 6: (4, 9, 5, 7, 11, 13), 7: (2, 3, 5, 7, 11, 13, 17)}[s]
    for _ in range(40000):
        c = [random.choice((0, 0, 1, 2, 3, 6, 12, -4, 30, 210, random.randint(-50, 50))) for _ in range(s)]
        if len(set(c)) == 1 or any(len({c[i] for i in range(s) if i != k}) == 1 for k in range(s)):
            continue
        P = [p ** random.randint(1, 6) for p in bases]
        g = 0
        for i, j in itertools.combinations(range(s), 2):
            g = gcd(g, P[i] * P[j] * (c[j] - c[i]))
        nz = [(i, j) for i, j in itertools.combinations(range(s), 2) if c[i] != c[j]]
        two = [(x, y) for x, y in itertools.combinations(nz, 2) if not set(x) & set(y)]
        assert two, c
        for x, y in two:
            d1, d2 = abs(c[x[0]] - c[x[1]]), abs(c[y[0]] - c[y[1]])
            assert (d1 * d2 // gcd(d1, d2)) % g == 0, (P, c, g, x, y)
        done += 1
print("cases", done, "| two disjoint pairs always, and g divides the lcm for every such choice")
