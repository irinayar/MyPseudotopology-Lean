"""The shortest relations r1 P1 + r2 P2 + r3 P3 = 0 for three bases, P_i = p_i^floor(Y/ln p_i).

H(Y) is the least max|r_i| over the non-zero integer relations.  The predicted exponent is
    tau = min over the sets A of at least two bases of (1 - lambda(A)) / (|A| - 1),
    lambda(A) = sum over the primes r of ln r * min over p in A of v_r(p) / ln p,
and ln H(Y) / Y is printed: the least and the largest value over all integer Y in a range.

The relations form a lattice of rank 2.  A basis is found exactly, reduced by the method of
Lagrange and Gauss, and the least maximum norm is taken over small combinations of the reduced
basis.  Integers are exact; the numbers floor(Y/ln p) are taken from floating-point logarithms.
"""
import itertools
import math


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


def lam(bases):
    fs = [factor(p) for p in bases]
    primes = set().union(*fs)
    return sum(math.log(r) * min(f.get(r, 0) / math.log(p) for f, p in zip(fs, bases)) for r in primes)


def tau(bases):
    return min((1 - lam(A)) / (len(A) - 1)
               for k in range(2, len(bases) + 1) for A in itertools.combinations(bases, k))


def egcd(a, b):
    x0, x1, y0, y1 = 1, 0, 0, 1
    while b:
        q, a, b = a // b, b, a % b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    return a, x0, y0


def relation_basis(P):
    a, b, c = P
    g, x, y = egcd(a, b)                       # a x + b y = g
    h = math.gcd(g, c)
    u = (b // g, -a // g, 0)
    v = (-x * (c // h), -y * (c // h), g // h)  # a v1 + b v2 + c v3 = 0
    return u, v


def dot(u, v):
    return sum(i * j for i, j in zip(u, v))


def reduce(u, v):
    if dot(u, u) > dot(v, v):
        u, v = v, u
    while True:
        n = dot(u, u)
        q = (2 * dot(u, v) + n) // (2 * n)      # nearest integer to u.v / u.u
        v = tuple(j - q * i for i, j in zip(u, v))
        if dot(v, v) >= n:
            return u, v
        u, v = v, u


def shortest(P):
    u, v = reduce(*relation_basis(P))
    for w in (u, v):
        assert dot(w, P) == 0
    return min(max(abs(a * i + b * j) for i, j in zip(u, v))
               for a in range(-3, 4) for b in range(-3, 4) if a or b)


def main():
    ranges = [(100, 200), (200, 400), (400, 800), (800, 1600)]
    for bases in [(2, 3, 5), (6, 10, 15), (6, 10, 14), (6, 10, 21), (10, 15, 7)]:
        print("bases", bases, " predicted tau = %.4f" % tau(bases),
              " (1 - lambda(all))/2 = %.4f" % ((1 - lam(bases)) / 2))
        for lo, hi in ranges:
            values = []
            for Y in range(lo, hi):
                P = tuple(p ** int(Y / math.log(p)) for p in bases)
                values.append(math.log(shortest(P)) / Y)
            print("   Y in [%4d,%4d):  ln H / Y from %.4f to %.4f" % (lo, hi, min(values), max(values)))


main()
