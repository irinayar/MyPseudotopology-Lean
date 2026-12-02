"""Smallest solutions of t1*P1 + ... + t4*P4 = D for four bases.  Run with python -I.

As unit_target.py, for four pairwise coprime bases: P_i(Y) = p_i ** floor(Y / ln p_i); for every stretch of constant
P_i with 5 < Y < YMAX the least m(Y) of max |t_i| over the integer solutions of t.P = D, exactly (a closest vector
problem in a lattice of rank 3: LLL basis, exact Gram-Schmidt, enumeration of all lattice points whose Euclidean distance
to the target is at most 2 times the best max-norm found so far), and q = m / exp(Y/3).  The criterion for the closed set
F to be finite asks for a D with q(Y) -> 0.  Printed: the part of the heights with q < delta, and for the blocks
[A, 2A] the largest and the smallest q.  Finitely many heights; nothing is decided for large Y.
Usage: python -I unit_target_four.py [YMAX] [D]        (defaults 400, 1)
"""
import math
import sys
from fractions import Fraction

BASES = ((2, 3, 5, 7), (3, 4, 5, 7), (2, 3, 7, 11))
DELTAS = (0.5, 0.2, 0.1, 0.05)


def ext_gcd(a, b):
    x0, x1, y0, y1 = 1, 0, 0, 1
    while b:
        q, (a, b) = a // b, (b, a % b)
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    return a, x0, y0


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def kernel_basis(P):
    n = len(P)
    cols = [[1 if i == j else 0 for i in range(n)] for j in range(n)]
    vals = list(P)
    for j in range(1, n):
        a, b = vals[0], vals[j]
        g, x, y = ext_gcd(a, b)
        c0 = [x * u + y * v for u, v in zip(cols[0], cols[j])]
        cj = [-(b // g) * u + (a // g) * v for u, v in zip(cols[0], cols[j])]
        cols[0], cols[j] = c0, cj
        vals[0], vals[j] = g, 0
    return cols[0], cols[1:]


def gso(B):
    n = len(B)
    star, mu, nrm = [], [[Fraction(0)] * n for _ in range(n)], []
    for i in range(n):
        v = [Fraction(x) for x in B[i]]
        for j in range(i):
            mu[i][j] = dot(B[i], star[j]) / nrm[j]
            v = [x - mu[i][j] * y for x, y in zip(v, star[j])]
        star.append(v)
        nrm.append(dot(v, v))
        mu[i][i] = Fraction(1)
    return star, mu, nrm


def lll(B):
    B = [list(v) for v in B]
    n = len(B)
    star, mu, nrm = gso(B)
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            q = round(mu[k][j])
            if q:
                B[k] = [x - q * y for x, y in zip(B[k], B[j])]
                for i in range(j):
                    mu[k][i] -= q * mu[j][i]
                mu[k][j] -= q
        if nrm[k] >= (Fraction(3, 4) - mu[k][k - 1] ** 2) * nrm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            star, mu, nrm = gso(B)
            k = max(k - 1, 1)
    star, mu, nrm = gso(B)
    return B, star, mu, nrm


def least_solution(P, D):
    """Exact least max |t_i| over the integers t with t.P = D (the P_i pairwise coprime)."""
    x0, K = kernel_basis(P)
    assert dot(x0, P) == 1
    v = [D * a for a in x0]
    B, star, mu, nrm = lll(K)
    n, dim = len(B), len(v)
    nu = [dot(v, star[i]) / nrm[i] for i in range(n)]
    vperp = dot(v, v) - sum(nu[i] ** 2 * nrm[i] for i in range(n))
    # Babai start
    c = [0] * n
    for i in range(n - 1, -1, -1):
        cen = -(nu[i] + sum(mu[j][i] * c[j] for j in range(i + 1, n)))
        c[i] = round(cen)
    best = max(abs(v[t] + sum(c[j] * B[j][t] for j in range(n))) for t in range(dim))
    cc = [0] * n

    def rec(i, used):
        nonlocal best
        if i < 0:
            w = [v[t] + sum(cc[j] * B[j][t] for j in range(n)) for t in range(dim)]
            h = max(abs(x) for x in w)
            if h < best:
                best = h
            return
        budget = dim * best * best - vperp - used
        if budget < 0:
            return
        cen = -(nu[i] + sum(mu[j][i] * cc[j] for j in range(i + 1, n)))
        r = math.isqrt(int(budget / nrm[i])) + 1
        for ci in range(math.floor(cen) - r - 1, math.ceil(cen) + r + 2):
            add = (ci - cen) ** 2 * nrm[i]
            if add <= budget:
                cc[i] = ci
                rec(i - 1, used + add)
        cc[i] = 0

    rec(n - 1, Fraction(0))
    return best


def stretches(bases, ymax):
    limit = ymax + 3.0
    jumps = []
    for i, p in enumerate(bases):
        v, k = p, 1
        while k * math.log(p) <= limit:
            jumps.append((v, i))
            v, k = v * p, k + 1
    jumps.sort()
    P = [1] * len(bases)
    for j, (v, i) in enumerate(jumps[:-1]):
        P[i] = v
        start, end = math.log(v), math.log(jumps[j + 1][0])
        if 5 < start < ymax:
            yield start, min(end, float(ymax)), tuple(P)


def main():
    ymax = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    D = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    blocks = []
    A = 8
    while 2 * A <= ymax:
        blocks.append(A)
        A *= 2
    for bases in BASES:
        data = [(s, e, math.log(least_solution(P, D))) for s, e, P in stretches(bases, ymax)]
        print("bases %s, D = %d: %d stretches" % (bases, D, len(data)), flush=True)
        total = data[-1][1] - data[0][0]
        for delta in DELTAS:
            measure = 0.0
            for s, e, logm in data:
                low = max(s, 3 * (logm - math.log(delta)))     # q < delta iff Y > 3 (ln m - ln delta)
                if low < e:
                    measure += e - low
            print("  delta %.2f: part of the heights with q < delta: %.4f" % (delta, measure / total), flush=True)
        for A in blocks:
            hi = [math.exp(logm - s / 3) for s, e, logm in data if s >= A and e <= 2 * A]
            lo = [math.exp(logm - e / 3) for s, e, logm in data if s >= A and e <= 2 * A]
            print("  block [%d,%d]: %d stretches, largest q %.3f, smallest q %.5f" % (A, 2 * A, len(hi), max(hi), min(lo)),
                  flush=True)


if __name__ == "__main__":
    main()
