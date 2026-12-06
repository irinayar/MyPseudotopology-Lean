"""Numerical check of Lemma 3.1 (counting in boxes with unequal sides) for small bases.

Sets B_j are lists of bases. N(Y) = #{(gamma_j): gamma_j in g_j^{-1}Z, 0 <= gamma_ref < 1,
|gamma_j - gamma_ref| <= exp(-r_j Y)}, ref = index of the largest r_j. Exact integer counting.
Predicted: V = max over partitions Q of the sets of v(Q) = sum_G lambda(U G) - sum_G max_G r + max r.
Finite Y only: the O(1) terms make convergence slow, so the slopes are only a rough check."""
import itertools
import math
import sys


def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def lam(bases):
    fs = [factor(b) for b in bases]
    primes = set().union(*[set(f) for f in fs])
    return sum(math.log(q) * min(f.get(q, 0) / math.log(b) for f, b in zip(fs, bases)) for q in primes)


def partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in partitions(rest):
        yield [[first]] + part
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]


def predicted(sets, r):
    best, arg = -1e9, None
    for Q in partitions(list(range(len(sets)))):
        val = sum(lam(sum((sets[j] for j in G), [])) - max(r[j] for j in G) for G in Q) + max(r)
        if val > best:
            best, arg = val, Q
    return best, arg


def gcd_of_powers(Y, bases):
    return math.gcd(*[b ** int(Y // math.log(b)) for b in bases])


def count(Y, sets, r):
    ref = max(range(len(sets)), key=lambda j: r[j])
    g = [gcd_of_powers(Y, s) for s in sets]
    others = [j for j in range(len(sets)) if j != ref]
    total = 0
    for a0 in range(g[ref]):
        prod = 1
        for j in others:
            q, rem = divmod(a0 * g[j], g[ref])
            frac, d = rem / g[ref], math.exp(-r[j] * Y) * g[j]
            n = (q + math.floor(frac + d)) - (q + math.ceil(frac - d)) + 1
            if n <= 0:
                prod = 0
                break
            prod *= n
        total += prod
        if prod == 0:
            continue
    return total, g


if __name__ == "__main__":
    sets = [[12, 18], [20, 50], [28, 98]]
    r = [float(x) for x in sys.argv[1:4]]
    ys = [float(x) for x in sys.argv[4:]] or [14, 16, 18, 20, 22, 24]
    print("lambdas", [round(lam(s), 4) for s in sets], "union", round(lam(sum(sets, [])), 4))
    best, arg = predicted(sets, r)
    print("predicted V", round(best, 4), "by", arg)
    prev = None
    for Y in ys:
        N, g = count(Y, sets, r)
        l = math.log(N) if N > 0 else float("-inf")
        print(Y, "N", N, "g", g, "lnN/Y %.3f" % (l / Y), "" if prev is None else "slope %.3f" % ((l - prev[1]) / (Y - prev[0])))
        prev = (Y, l)
