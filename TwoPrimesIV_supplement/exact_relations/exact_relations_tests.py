"""Random exact tests which try to falsify the statements of the exact-relation block of TwoPrimesIV appendix B
and two small additions.  Standard library only.  Usage: python -I audit_exact.py"""
import itertools, math, random
from fractions import Fraction as F

random.seed(20261130)


def lll(B, delta=F(3, 4), weight=None):
    B = [list(v) for v in B]
    w = weight or [1] * len(B[0])
    dot = lambda a, b: sum(F(x) * y / (wi * wi) for x, y, wi in zip(a, b, w))
    def gso():
        S, mu = [], [[F(0)] * len(B) for _ in B]
        for i, b in enumerate(B):
            v = [F(x) for x in b]
            for j in range(i):
                mu[i][j] = dot(b, S[j]) / dot(S[j], S[j])
                v = [a - mu[i][j] * c for a, c in zip(v, S[j])]
            S.append(v)
        return S, mu
    k = 1
    S, mu = gso()
    while k < len(B):
        for j in range(k - 1, -1, -1):
            q = round(mu[k][j])
            if q:
                B[k] = [a - q * c for a, c in zip(B[k], B[j])]
                S, mu = gso()
        if dot(S[k], S[k]) >= (delta - mu[k][k - 1] ** 2) * dot(S[k - 1], S[k - 1]):
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            S, mu = gso()
            k = max(k - 1, 1)
    return B


def kernel(w):
    """basis of {z : sum w z = 0} and a vector of value gcd(w), by column operations"""
    n = len(w)
    cols = [[int(i == j) for i in range(n)] for j in range(n)]
    vals = list(w)
    while sum(1 for v in vals if v) > 1:
        p = min((i for i in range(n) if vals[i]), key=lambda i: abs(vals[i]))
        for i in range(n):
            if i != p and vals[i]:
                q = vals[i] // vals[p]
                vals[i] -= q * vals[p]
                cols[i] = [a - q * b for a, b in zip(cols[i], cols[p])]
    p = next(i for i in range(n) if vals[i])
    if vals[p] < 0:
        vals[p], cols[p] = -vals[p], [-a for a in cols[p]]
    return [cols[i] for i in range(n) if i != p], cols[p], vals[p]


def dist(x):
    return abs(x - round(x))


def Pn(l, k):
    """sup over m >= 1 of the distance of k / l^(m^2) from the integers, exactly"""
    best, m = F(0), 1
    while True:
        q = l ** (m * m)
        best = max(best, dist(F(k, q)))
        if q > 4 * abs(k) and F(abs(k), q) <= best:
            return best
        if k == 0:
            return F(0)
        m += 1


def solve(rows, target):
    """x with sum x_i rows_i = target (least squares exact; target lies in the span)"""
    n = len(rows)
    G = [[sum(a * b for a, b in zip(rows[i], rows[j])) for j in range(n)] + [sum(a * b for a, b in zip(rows[i], target))] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if G[r][c])
        G[c], G[p] = G[p], G[c]
        for r in range(n):
            if r != c and G[r][c]:
                f = G[r][c] / G[c][c]
                G[r] = [a - f * b for a, b in zip(G[r], G[c])]
    return [G[i][n] / G[i][i] for i in range(n)]


def det(M):
    M = [[F(x) for x in r] for r in M]
    d = F(1)
    for c in range(len(M)):
        p = next((r for r in range(c, len(M)) if M[r][c]), None)
        if p is None:
            return F(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, len(M)):
            f = M[r][c] / M[c][c]
            M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return d


# 1. phase proposition and covolume proposition, random instances
phase_hits = phase_tests = covol = 0
for trial in range(400):
    h = random.choice([2, 3, 4])
    while True:
        w = [random.choice([-1, 1]) * random.randint(1, 40) for _ in range(h)]
        if math.gcd(*w) == 1:
            break
    J = [random.randint(1, 60) for _ in range(h)]
    ker, _, g = kernel(w)
    assert g == 1 and all(sum(a * b for a, b in zip(r, w)) == 0 for r in ker)
    R = lll(ker, weight=J) if h > 2 else ker
    eta = max(sum(F(abs(r[j]), J[j]) for j in range(h)) for r in R)
    T = max(J[j] * abs(w[j]) for j in range(h))
    # covolume: Gram determinant of the scaled kernel basis equals |Jw|^2 / prod J^2
    A = [[F(r[j], J[j]) for j in range(h)] for r in ker]
    gram = det([[sum(a * b for a, b in zip(x, y)) for y in A] for x in A])
    assert gram == F(sum((J[j] * w[j]) ** 2 for j in range(h)), math.prod(J) ** 2)
    S = [[F(r[j], J[j]) for j in range(h)] for r in R]
    assert float(eta) ** (2 * (h - 1)) >= float(gram) * (1 - 1e-12)
    covol += 1
    c = F(999, 1000) / eta
    N = 997
    for a in range(N):
        theta = F(a, N)
        phase_tests += 1
        if max(J[j] * dist(w[j] * theta) for j in range(h)) < c:
            phase_hits += 1
            assert dist(theta) < c / T, (w, J, R, theta)
        if a % 7:
            continue
print("phase: %d instances x grid, %d points with the premise, no violation; covolume identity exact in %d cases" % (400, phase_hits, covol))

# 2. bridge proposition
done = hits = 0
for trial in range(300):
    h = random.choice([2, 3])
    u = random.choice([7, 11, 13, 16, 27, 31])
    while True:
        w = [random.randint(1, 30) for _ in range(h)]
        if math.gcd(u, *w) == 1:
            break
    ker, one, g = kernel(w + [u])
    L = [v[:h] for v in ker]
    # rows of the congruence lattice: take a reduced independent set
    basis = []
    for v in sorted(lll(L) if len(L) > 1 else L, key=lambda v: sum(map(abs, v))):
        if det([[sum(a * b for a, b in zip(x, y)) for y in basis + [v]] for x in basis + [v]]) != 0:
            basis.append(v)
        if len(basis) == h:
            break
    if len(basis) < h:
        continue
    assert all(sum(a * b for a, b in zip(r, w)) % u == 0 for r in basis)
    r = [sum(abs(row[j]) for row in basis) for j in range(h)]
    J = [F(random.randint(20, 400)) for _ in range(h)]
    Js = F(random.randint(1, 50))
    Acal = sum(F(r[j]) / J[j] for j in range(h)) + F(sum(r[j] * w[j] for j in range(h)), u) / Js
    c = min(1 / Acal, u * Js / 10)
    done += 1
    N = 10 * u * 13 + 1
    for a in range(N):
        theta = F(a, N)
        if dist(theta) > F(1, 10):
            ok = any(J[j] * dist(w[j] * theta) >= c for j in range(h)) or Js * dist(u * theta) >= c
            assert ok, (u, w, basis, J, Js, theta)
            hits += 1
print("bridge: %d instances, %d phases away from the integers, no violation" % (done, hits))

# 3. range proposition with true prime-square digits
checked = inst = 0
small_radius = 0
for D, p, q, extra in [(40, 2, 3, 0), (50, 2, 3, 0), (100, 2, 3, 0), (200, 2, 3, 1), (500, 2, 3, 1), (1000, 2, 3, 1), (100, 2, 5, 0), (300, 3, 5, 0)]:
    digs = {}
    for l in (p, q):
        n = 1
        while l ** (2 * n - 1) < D:
            n += 1
        digs[l] = list(range(n, n + 3 + extra))
    for lp, lq in [(digs[p], digs[q]), (digs[p][:2], digs[q][:2]), (digs[p][::2], digs[q][:3])]:
        items = [(p, n) for n in lp] + [(q, n) for n in lq]
        w = [l ** ((n - 1) ** 2) for l, n in items]
        J = [l ** (2 * n - 1) // D for l, n in items]
        assert min(J) >= 1
        ker, z1, g = kernel(w)
        assert g == 1
        R = lll(ker, weight=J)
        h = len(w)
        sig = max(F(sum(abs(row[j]) for row in R), 2 * J[j]) for j in range(h))
        rr, ss = max(lp), max(lq)
        A = max(p ** (rr * rr), q ** (ss * ss))
        for S in (sig, sig * 3 / 2):
            H = 4 * S * A / D
            if H < 2:
                continue
            X = math.ceil(H)
            eps = 4 * S / D
            inst += 1
            if eps < F(1, 2):
                small_radius += 1
            v = [F(J[j] * w[j]) for j in range(h)]
            M2 = sum(x * x for x in v)
            vecs = [[F(row[j], J[j]) for j in range(h)] for row in R]
            tmax = X // 12
            ts = {0, 1, -1, tmax, -tmax} | {random.randint(-tmax, tmax) for _ in range(40)}
            for t in ts:
                if abs(t) > tmax:
                    continue
                z0 = [x * t for x in z1]
                target = [F(z0[j], J[j]) - t * v[j] / M2 for j in range(h)]
                x = solve(vecs, target)
                z = z0[:]
                for coef, row in zip(x, R):
                    n_ = round(coef)
                    z = [a - n_ * b for a, b in zip(z, row)]
                assert sum(a * b for a, b in zip(z, w)) == t
                k = sum(z[j] * w[j] for j in range(h) if items[j][0] == q)
                assert abs(k) < X, ("height", D, k, X)
                assert Pn(q, k) < eps and Pn(p, k - t) < eps, ("norm", D, p, q, t, float(eps))
                checked += 1
print("range: %d instances (%d with radius below 1/2), %d targets, no violation" % (inst, small_radius, checked))

# 4. dual-gap upper bound, by listing all residues
n = 0
for trial in range(300):
    h = random.choice([2, 3, 4])
    u = random.choice([9, 27, 81, 125, 243])
    w = [random.randint(1, u) for _ in range(h)]
    if math.gcd(u, *w) != 1:
        continue
    N = [random.randint(1, 15) for _ in range(h)]
    best = min(min(N) ** 2, min(sum((N[j] * dist(F(b * w[j], u))) ** 2 for j in range(h)) for b in range(1, u)))
    assert math.sqrt(best) <= math.sqrt(h) * (math.prod(N) / u) ** (1 / h) * (1 + 1e-12), (u, w, N)
    n += 1
print("dual gap bound: %d instances, no violation" % n)

# 5. the inequality for the exponent
worst = 1e9
cases = 0
for p, q in [(2, 3), (2, 5), (2, 7), (3, 5), (5, 7), (7, 11), (2, 101), (11, 13)]:
    a, b = math.log(p), math.log(q)
    c1 = 1 / math.sqrt(a) + 1 / math.sqrt(b)
    c0 = (1 / a + 1 / b) / 4
    xS = ((c1 + math.sqrt(c1 * c1 - 4 * c0)) / 2) ** 2
    assert c0 > 1 / (4 * a)
    for i in range(1, 2000):
        x = c0 + (xS - c0) * i / 2000
        delta = x - c1 * math.sqrt(x) + c0
        d = -delta / (c1 * math.sqrt(x) - 2 * c0)
        assert delta < 0 and 0 < d < 1
        val = x / (1 - d) ** 2
        assert val > xS * (1 - 1e-9), (p, q, x, val, xS)
        cases += 1
    x = 1 / (4 * a) + (c0 - 1 / (4 * a)) / 2
    d = -(x - c1 * math.sqrt(x) + c0) / (c1 * math.sqrt(x) - 2 * c0)
    assert d >= 1
print("exponent inequality: %d points for eight pairs, no violation; d >= 1 below c0" % cases)

# 6. five-point set: kappa_D = 3uD/(2D^2+1), computed from the definition for small D (the formula needs u >= D)
for D, u in [(5, 5), (5, 17), (10, 23), (12, 50)]:
    v = 20 * D * u + 1
    K0 = sum((D - abs(m)) ** 2 for m in range(-D + 1, D))
    total = 0.0
    for xi in range(u):
        theta = xi * v / u
        total += sum((D - abs(m)) ** 2 * math.cos(2 * math.pi * m * theta) for m in range(-D + 1, D)) / K0
    assert abs(total - 3 * u * D / (2 * D * D + 1)) < 1e-8, (D, u, total)
print("five-point formula: agrees with the definition in four cases")
