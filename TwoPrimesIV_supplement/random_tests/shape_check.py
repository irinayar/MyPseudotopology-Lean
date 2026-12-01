"""Random tests of the two divisibility steps used for the shape of short relations. Run with python -I.

1. J: indices with x_i = t_i P_i != 0, gcd(t_i : i in J) = 1, G = gcd(t_i P_i).  Then G^(m-1) divides prod t_i,
   and every prime of G divides a base.  (The sum-zero condition is not needed for this step.)
2. Real relations: for r' P' = (a/b) r P with Q_i = P'_i/P_i, tested: b divides every r_i, and
   prod Q_i divides a * prod gcd(Q_i, r_i).
"""
import random
from math import gcd

random.seed(5)
BASES = [(2, 3, 5), (4, 9, 5, 7), (2, 3, 5, 7, 11), (8, 9, 25, 7)]


def prod(v):
    out = 1
    for x in v:
        out *= x
    return out


def smooth_part(x, bases):
    x, out = abs(x), 1
    for b in bases:
        g = gcd(x, b)
        while g > 1:
            x //= g
            out *= g
            g = gcd(x, b)
    return out


n1 = n2 = 0
for _ in range(200000):
    bases = random.choice(BASES)
    s = len(bases)
    m = random.randint(2, s)
    J = random.sample(range(s), m)
    P = [p ** random.randint(0, 6) for p in bases]
    t = []
    for i in J:
        v = random.randint(1, 30)
        for q in (2, 3, 5, 7, 11):
            v *= q ** random.choice((0, 0, 0, 1, 2, 3))
        t.append(v * random.choice((1, -1)))
    d = 0
    for v in t:
        d = gcd(d, v)
    t = [v // d for v in t]
    G = 0
    for v, i in zip(t, J):
        G = gcd(G, v * P[i])
    assert prod(t) % G ** (m - 1) == 0, (bases, J, P, t, G)
    assert smooth_part(G, bases) == G, (bases, G)
    n1 += G > 1

for _ in range(100000):
    bases = random.choice(BASES)
    s = len(bases)
    n = [random.randint(0, 4) for _ in bases]
    up = [random.randint(0, 3) for _ in bases]
    P = [p ** k for p, k in zip(bases, n)]
    Q = [p ** k for p, k in zip(bases, up)]
    # a relation r' among P' = P*Q, and r defined by r_i P_i proportional to r'_i P'_i
    w = [random.randint(-9, 9) for _ in range(s - 1)]
    w.append(-sum(w))
    if not any(w):
        continue
    L = 1
    for i in range(s):
        full = P[i] * Q[i]
        need = full // gcd(full, w[i]) if w[i] else 1
        L = L * need // gcd(L, need)
    rp = [L * w[i] // (P[i] * Q[i]) for i in range(s)]
    M = 1
    for i in range(s):
        need = P[i] // gcd(P[i], w[i]) if w[i] else 1
        M = M * need // gcd(M, need)
    r = [M * w[i] // P[i] for i in range(s)]
    a, b = L, M          # r'_i P'_i = (a/b) r_i P_i
    g = gcd(a, b)
    a, b = a // g, b // g
    for i in range(s):
        assert rp[i] * Q[i] * b == a * r[i]
        assert r[i] % b == 0, (bases, r, a, b)
    assert (a * prod(gcd(Q[i], r[i]) for i in range(s))) % prod(Q) == 0, (bases, r, Q, a)
    n2 += 1
print("step 1: 200000 cases,", n1, "with G > 1 | step 2:", n2, "cases | all assertions passed")
