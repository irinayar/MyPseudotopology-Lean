"""Numerical stress test of prop:minima for four bases. Run with python -I.

H2(Y): second successive minimum, in the max norm, of the lattice of relations r.P(Y) = 0.
Claim looked at (explicit form): with 6 P^2 a^3 < 1, D = 2 a^2, no interval on which H2(Y) <= a e^(Y/3)
reaches from u beyond 2u + (3/4) ln(2 P^2 D^2), nor (a fortiori) from u to 3u.
The computed values are also compared with e^Y / (6 P): they are only upper bounds, so this does not test
the lower bound for the product of the true minima.
The minima are found from an LLL-reduced basis (exact arithmetic) by trying all combinations with
coefficients up to 6 in modulus; this gives upper bounds for them, certain to be exact only if the
coefficients of the minimal vectors are that small.
"""
import itertools
import math
import sys
from fractions import Fraction


def ext_gcd(a, b):
    x0, x1, y0, y1 = 1, 0, 0, 1
    while b:
        q, (a, b) = a // b, (b, a % b)
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    return a, x0, y0


def kernel_basis(P):
    """A basis of {r : r.P = 0}, by unimodular column operations."""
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
    return cols[1:]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def lll(B):
    B = [list(v) for v in B]
    n = len(B)

    def gso():
        star, mu, nrm = [], [[Fraction(0)] * n for _ in range(n)], []
        for i in range(n):
            v = [Fraction(x) for x in B[i]]
            for j in range(i):
                mu[i][j] = dot(B[i], star[j]) / nrm[j]
                v = [x - mu[i][j] * y for x, y in zip(v, star[j])]
            star.append(v)
            nrm.append(dot(v, v))
        return mu, nrm

    mu, nrm = gso()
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
            mu, nrm = gso()
            k = max(k - 1, 1)
    return B


def rank(vs):
    m = [[Fraction(x) for x in v] for v in vs]
    r = 0
    for col in range(len(m[0])):
        piv = next((i for i in range(r, len(m)) if m[i][col]), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        for i in range(r + 1, len(m)):
            f = m[i][col] / m[r][col]
            m[i] = [x - f * y for x, y in zip(m[i], m[r])]
        r += 1
    return r


COEFF = [c for c in itertools.product(range(-6, 7), repeat=3)
         if next((x for x in c if x), 0) > 0]


def minima(P):
    B = lll(kernel_basis(P))
    for v in B:
        assert dot(v, P) == 0
    vecs = []
    for c in COEFF:
        v = [c[0] * x + c[1] * y + c[2] * z for x, y, z in zip(*B)]
        vecs.append((max(map(abs, v)), v))
    vecs.sort(key=lambda t: t[0])
    chosen, lam = [], []
    for h, v in vecs:
        if rank(chosen + [v]) > len(chosen):
            chosen.append(v)
            lam.append(h)
            if len(chosen) == 3:
                return lam


def main():
    ymax = float(sys.argv[1]) if len(sys.argv) > 1 else 200.0
    for bases in ((2, 3, 5, 7), (3, 4, 5, 7), (2, 3, 7, 11)):
        P0 = max(bases)
        jumps = []
        for i, p in enumerate(bases):
            v = p
            while math.log(v) <= ymax + 3:
                jumps.append((v, i))
                v *= p
        jumps.sort()
        P = [1, 1, 1, 1]
        data = [(0.0, math.log(jumps[0][0]), minima(P))]
        for j, (v, i) in enumerate(jumps[:-1]):
            P[i] = v
            s, e = math.log(v), math.log(jumps[j + 1][0])
            if s < ymax:
                data.append((s, min(e, ymax), minima(P)))
        worst = min(sum(map(math.log, lam)) - s_e for s_e, lam in ((e, lam) for s, e, lam in data))
        assert worst > -math.log(6 * P0) - 1e-9, worst
        a = 0.999 * (1.0 / (6 * P0 * P0)) ** (1.0 / 3)
        D = 2 * a * a
        const = 0.75 * math.log(2 * P0 * P0 * D * D)
        for factor in (1.0, 3.0, 6.0):
            aa = a * factor
            good = []
            for s, e, lam in data:
                low = max(s, 3 * math.log(lam[1] / aa))
                if low < e:
                    if good and low <= good[-1][1] + 1e-12:
                        good[-1][1] = e
                    else:
                        good.append([low, e])
            part = sum(v - u for u, v in good) / ymax
            late = [(u, v) for u, v in good if v < ymax and u >= 10]
            ratio = max((v / u for u, v in late), default=0.0)
            line = ("bases %s a x %.0f: part with H2 <= a e^(Y/3): %.5f, intervals %d, largest v/u (u>=10) %.3f"
                    % (bases, factor, part, len(good), ratio))
            if factor == 1.0:
                excess = max((v - 2 * u - const for u, v in good), default=float("-inf"))
                line += ", largest v - 2u - const %.3f (claim: <= 0)" % excess
            print(line, flush=True)


if __name__ == "__main__":
    main()
