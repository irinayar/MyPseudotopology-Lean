"""Random tests of the linear-algebra steps in prop:minima. Run with python -I."""
import itertools
import random
from math import gcd


def det(m):
    n = len(m)
    if n == 0:
        return 1
    m = [row[:] for row in m]
    sign, prev = 1, 1
    for k in range(n - 1):  # Bareiss, exact
        if m[k][k] == 0:
            for i in range(k + 1, n):
                if m[i][k]:
                    m[k], m[i] = m[i], m[k]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                m[i][j] = (m[i][j] * m[k][k] - m[i][k] * m[k][j]) // prev
        prev = m[k][k]
    return sign * m[n - 1][n - 1]


def kernel(rows, s):
    """Z-basis of {x in Z^s : row.x = 0}, by unimodular column operations."""
    a = [row[:] for row in rows]
    u = [[int(i == j) for j in range(s)] for i in range(s)]  # columns of u

    def addcol(i, j, q):  # column i -= q * column j
        for r in a:
            r[i] -= q * r[j]
        for r in u:
            r[i] -= q * r[j]

    def swap(i, j):
        for r in a:
            r[i], r[j] = r[j], r[i]
        for r in u:
            r[i], r[j] = r[j], r[i]

    lead = 0
    for r in range(len(a)):
        while True:
            nz = [j for j in range(lead, s) if a[r][j]]
            if len(nz) <= 1:
                break
            p = min(nz, key=lambda j: abs(a[r][j]))
            for j in nz:
                if j != p:
                    addcol(j, p, a[r][j] // a[r][p])
        nz = [j for j in range(lead, s) if a[r][j]]
        if nz:
            swap(lead, nz[0])
            lead += 1
    return [[u[i][j] for i in range(s)] for j in range(lead, s)]


random.seed(7)
trials = special = 0
for s in (3, 4, 5, 6):
    bases = {3: (2, 3, 5), 4: (2, 3, 5, 7), 5: (2, 3, 5, 7, 11), 6: (4, 9, 5, 7, 11, 13)}[s]
    for _ in range(1500):
        P = [p ** random.randint(1, 5) for p in bases]
        if random.random() < 0.15:  # all c_i but one equal
            c = [0] * s
            c[random.randrange(s)] = random.randint(1, 60) * random.choice((-1, 1))
        else:
            c = [random.randint(-12, 12) * random.choice((1, 1, 2, 3, 5, 6)) for _ in range(s)]
        if len(set(c)) == 1:
            continue
        rows = [P, [ci * pi for ci, pi in zip(c, P)]]
        basis = kernel(rows, s)
        assert len(basis) == s - 2
        assert all(sum(x * y for x, y in zip(r, v)) == 0 for r in rows for v in basis)
        pairs = list(itertools.combinations(range(s), 2))
        minors = {ij: P[ij[0]] * P[ij[1]] * (c[ij[1]] - c[ij[0]]) for ij in pairs}
        g = 0
        for v in minors.values():
            g = gcd(g, v)
        # random independent vectors of the kernel
        while True:
            T = [[random.randint(-3, 3) for _ in range(s - 2)] for _ in range(s - 2)]
            if det(T):
                break
        vecs = [[sum(T[i][k] * basis[k][j] for k in range(s - 2)) for j in range(s)] for i in range(s - 2)]
        m = abs(det(T))
        for ij in pairs:
            keep = [j for j in range(s) if j not in ij]
            val = det([[v[j] for j in keep] for v in vecs])
            assert abs(val) == m * abs(minors[ij]) // g, (P, c, ij, val, m, g)
        # the bound on g
        const_off = [k for k in range(s) if len({c[i] for i in range(s) if i != k}) == 1]
        if const_off:
            k = const_off[0]
            d = abs(c[k] - c[(k + 1) % s])
            assert g == P[k] * d, (P, c, g)
            special += 1
        else:
            prod = abs(next(c[j] - c[i] for i, j in pairs if c[i] != c[j]))
            for k in range(s):
                prod *= abs(next(c[j] - c[i] for i, j in pairs if k not in (i, j) and c[i] != c[j]))
            assert prod % g == 0, (P, c, g, prod)
            assert g <= (2 * max(map(abs, c))) ** (s + 1)
        # independence bound: s-1 independent relations
        rel = kernel([P], s)
        assert len(rel) == s - 1
        minors1 = [det([[v[j] for j in range(s) if j != i] for v in rel]) for i in range(s)]
        assert all(abs(minors1[i]) == P[i] for i in range(s)), (P, minors1)
        trials += 1
print("trials", trials, "| with all c_i but one equal", special, "| all assertions passed")
