"""Exact test of the identities used for the effective bound with s pairwise coprime bases.

For rational numbers xi = a/b with a large denominator b (prime to the bases) the marks are computed exactly,
as far as the distance bounds can be trusted.  Checked at every step i:
  1. the integer N of the two bases with the oldest last marks, its size, and N != 0 when xi is far enough
     from the grid, hence z_{i+1} <= z_{i-s+2} + z_{i-s+1} + c0;
  2. M = N u^a + f v^m when the next mark belongs to one of the two bases, and the size of M;
  3. the identities d_m = d_{m-s+1} + d_{m-s} + L_{m-1} - L_m and w_{n+1} = lam w_n + c0 - L_n.
Usage: python -I several_check.py
"""
import math
import random
from fractions import Fraction


def digits_marks(xi, base, places, nonzero):
    """alpha[k] for k = 0..places and the marks 1 <= k <= places."""
    alpha, power = [], 1
    for k in range(places + 1):
        floor_k = math.floor(xi * power)
        if nonzero:
            alpha.append(Fraction(floor_k, power))
        else:
            nxt = math.floor(xi * power * base) - base * floor_k
            alpha.append(Fraction(floor_k, power) + Fraction(nxt, power * (base - 1)))
        power *= base
    marks = [k for k in range(1, places + 1) if alpha[k] != alpha[k - 1]]
    return alpha, marks


def root(s):
    lo, hi = 1.0, 2.0
    for _ in range(100):
        mid = (lo + hi) / 2
        if mid ** s - mid - 1 > 0:
            hi = mid
        else:
            lo = mid
    return lo


def run(bases, nonzero, rng, top, kind):
    s = len(bases)
    P = max(bases)
    G = 1
    for p in bases:
        G *= p - 1
    c0 = math.log(2 * G * P)
    if kind == "random":
        den = 10 ** 400 + 267
        xi = Fraction(rng.randrange(1, den), den)
    else:  # sparse digits in all bases: sum of a few reciprocals of large powers
        xi = Fraction(0)
        e = 5.0
        while e < top * 1.6:
            p = rng.choice(bases)
            xi += Fraction(rng.randrange(1, p), p ** max(1, int(e / math.log(p))))
            e *= rng.uniform(1.25, 1.9)
    places = {p: int(top / math.log(p)) + 2 for p in bases}
    data = {p: digits_marks(xi, p, places[p], nonzero) for p in bases}
    dist = min(abs(xi - Fraction(round(xi * G), G)), Fraction(1))
    if dist == 0:
        return 0, 0
    delta_log = math.log(P) - (math.log(dist.numerator) - math.log(dist.denominator))
    events = sorted((k * math.log(p), p, k) for p in bases for k in data[p][1])
    events = [e for e in events if e[0] <= top - 3 * math.log(P)]
    z = [e[0] for e in events]
    n = len(z)

    def Z(i):  # 1-based, zero below 1
        return z[i - 1] if i >= 1 else 0.0

    steps = identities = 0
    for i in range(1, n - 1):
        last = {p: 0 for p in bases}
        for j in range(i):
            last[events[j][1]] = events[j][2]
        order = sorted(bases, key=lambda p: last[p] * math.log(p))
        u, v = order[0], order[1]
        ku, kv = last[u], last[v]
        N = G * Fraction(u) ** ku * Fraction(v) ** kv * (data[u][0][ku] - data[v][0][kv])
        assert N.denominator == 1
        yu, yv = ku * math.log(u), kv * math.log(v)
        assert yu <= Z(i - s + 1) + 1e-9 and yv <= Z(i - s + 2) + 1e-9
        assert N == 0 or math.log(abs(N)) <= yu + yv - Z(i + 1) + c0 + 1e-9
        if Z(i + 1) > delta_log:
            assert N != 0
            assert Z(i + 1) <= Z(i - s + 2) + Z(i - s + 1) + c0 + 1e-9
        steps += 1
        w = events[i][1]  # base of the mark z_{i+1}
        if w in (u, v):
            other = v if w == u else u
            kw, kw2, m = last[w], events[i][2], last[other]
            a = kw2 - kw
            diff = data[w][0][kw2] - data[w][0][kw]
            fp = diff * (w - 1) * w ** kw2
            assert fp.denominator == 1 and 0 < abs(fp) <= (w - 1) ** 2
            f = Fraction(G, w - 1) * fp
            assert f.denominator == 1
            Nw = G * Fraction(w) ** kw * Fraction(other) ** m * (data[w][0][kw] - data[other][0][m])
            M = G * Fraction(w) ** kw2 * Fraction(other) ** m * (data[w][0][kw2] - data[other][0][m])
            assert M == Nw * w ** a + f * other ** m
            assert M == 0 or math.log(abs(M)) <= Z(i + 1) + m * math.log(other) - Z(i + 2) + c0 + 1e-9
            identities += 1
    lam = root(s)

    def L(m):
        return Z(m - s + 2) + Z(m - s + 1) + c0 - Z(m + 1)

    def d(m):
        return Z(m + 1) - Z(m)

    def W(m):
        total = sum(lam ** k * Z(m - k) for k in range(s - 1))
        return total + (lam ** (s - 1) - 1) * Z(m - s + 1)

    for m in range(s + 2, n - 2):
        assert abs(d(m) - (d(m - s + 1) + d(m - s) + L(m - 1) - L(m))) < 1e-6
        assert abs(W(m + 1) - (lam * W(m) + c0 - L(m))) < 1e-6
    return steps, identities


def main():
    rng = random.Random(20261203)
    total = [0, 0]
    for bases in ([2, 3], [3, 5], [2, 3, 5], [3, 4, 5], [2, 3, 5, 7], [2, 5, 7, 9, 11]):
        for nonzero in (False, True):
            for kind in ("random", "sparse"):
                for _ in range(3):
                    s, i = run(bases, nonzero, rng, 420.0, kind)
                    total[0] += s
                    total[1] += i
        print(bases, "done; steps, identities so far:", total[0], total[1])
    print("all checks passed")


if __name__ == "__main__":
    main()
