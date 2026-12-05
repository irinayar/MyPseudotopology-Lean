"""Successive minima of the integer relations among P_1, ..., P_4, P_i = p_i^floor(Y/ln p_i).

The predicted exponents tau_1 <= tau_2 <= tau_3 are the slopes of the lower convex hull of the points
    (4 - number of blocks,  sum over the blocks B of (1 - lambda(B)))
over all partitions of the bases, where lambda(B) is the sum over the primes r of
ln r * min over p in B of v_r(p) / ln p.

The relation lattice has rank 3.  An exact basis is found and reduced by the LLL method with rational
arithmetic; the maximum norms of the reduced vectors agree with the successive minima up to constant
factors, so ln of them divided by Y should approach the exponents.  The numbers floor(Y/ln p) are taken
from floating-point logarithms; the rest is exact.
"""
import math
from fractions import Fraction


def factor(n):
    out, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def lam(block):
    fs = [factor(p) for p in block]
    primes = set().union(*fs)
    return sum(math.log(r) * min(f.get(r, 0) / math.log(p) for f, p in zip(fs, block)) for r in primes)


def partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in partitions(rest):
        yield [[first]] + part
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]


def exponents(bases):
    s = len(bases)
    best = {}
    for q in partitions(list(bases)):
        k = s - len(q)
        d = sum(1 - lam(b) for b in q)
        best[k] = min(d, best.get(k, d))
    # lower convex hull of the points (k, best[k])
    hull = []
    for k in sorted(best):
        p = (k, best[k])
        while len(hull) >= 2 and ((hull[-1][0] - hull[-2][0]) * (p[1] - hull[-2][1])
                                  - (hull[-1][1] - hull[-2][1]) * (p[0] - hull[-2][0])) <= 1e-12:
            hull.pop()
        hull.append(p)
    taus = []
    for (a, u), (b, v) in zip(hull, hull[1:]):
        taus += [(v - u) / (b - a)] * (b - a)
    return taus


def kernel_basis(P):
    n = len(P)
    cols = [[int(i == j) for i in range(n)] for j in range(n)]
    vals = list(P)
    for j in range(1, n):
        while vals[j]:
            q = vals[0] // vals[j]
            vals[0], vals[j] = vals[j], vals[0] - q * vals[j]
            cols[0], cols[j] = cols[j], [a - q * b for a, b in zip(cols[0], cols[j])]
    return cols[1:]


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def lll(basis, delta=Fraction(3, 4)):
    b = [list(v) for v in basis]
    n = len(b)

    def gram_schmidt():
        star, mu, norms = [], [[Fraction(0)] * n for _ in range(n)], []
        for i in range(n):
            v = [Fraction(x) for x in b[i]]
            for j in range(i):
                mu[i][j] = dot(b[i], star[j]) / norms[j]
                v = [a - mu[i][j] * c for a, c in zip(v, star[j])]
            star.append(v)
            norms.append(dot(v, v))
        return mu, norms

    mu, norms = gram_schmidt()
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            q = math.floor(mu[k][j] + Fraction(1, 2))
            if q:
                b[k] = [a - q * c for a, c in zip(b[k], b[j])]
                for i in range(j):
                    mu[k][i] -= q * mu[j][i]
                mu[k][j] -= q
        if norms[k] >= (delta - mu[k][k - 1] ** 2) * norms[k - 1]:
            k += 1
        else:
            b[k], b[k - 1] = b[k - 1], b[k]
            mu, norms = gram_schmidt()
            k = max(k - 1, 1)
    return b


def main():
    for bases in [(2, 3, 5, 7), (6, 10, 15, 7), (6, 10, 14, 15), (30, 42, 70, 105), (6, 35, 10, 21)]:
        print("bases", bases, " predicted tau =", " ".join("%.4f" % t for t in exponents(bases)))
        for Y in (150, 300, 600):
            P = [p ** int(Y / math.log(p)) for p in bases]
            red = lll(kernel_basis(P))
            for r in red:
                assert dot(r, P) == 0
            sizes = sorted(math.log(max(abs(x) for x in r)) / Y for r in red)
            print("   Y = %4d:  ln size / Y = %s" % (Y, " ".join("%.4f" % v for v in sizes)))


main()
