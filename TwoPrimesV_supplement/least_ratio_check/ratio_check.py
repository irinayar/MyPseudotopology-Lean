"""Compare two quantities for sets of bases with no common prime.

T* = largest (lambda(B_1)+...+lambda(B_m))/(m-1) over partitions of the bases into m >= 2 blocks,
rho* = least cost of a merge tree (found by joining the pair of least rho).
lambda(A) = sum over primes r of ln r * min over p in A of v_r(p)/ln p.
rho(A,B)  = sum over r of ln r * max(e_A(r), e_B(r)).
One must have s/(s-1) <= T* <= rho* <= 2.  Usage: python -I ratio_check.py
"""
import math
import random


def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def evec(p):
    return {r: v / math.log(p) for r, v in factor(p).items()}


def meet(a, b):
    return {r: min(a[r], b[r]) for r in a if r in b}


def lam(a):
    return sum(v * math.log(r) for r, v in a.items())


def rho(a, b):
    return sum(max(a.get(r, 0), b.get(r, 0)) * math.log(r) for r in set(a) | set(b))


def partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in partitions(rest):
        yield [[first]] + part
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]


def block_vector(bases, block):
    v = evec(bases[block[0]])
    for i in block[1:]:
        v = meet(v, evec(bases[i]))
    return v


def t_star(bases):
    best, where = 0.0, None
    for part in partitions(list(range(len(bases)))):
        m = len(part)
        if m < 2:
            continue
        value = sum(lam(block_vector(bases, b)) for b in part) / (m - 1)
        if value > best + 1e-12:
            best, where = value, [[bases[i] for i in b] for b in part]
    return best, where


def rho_star(bases):
    sets = [evec(p) for p in bases]
    cost = 0.0
    while True:
        value, i, j = min((rho(sets[i], sets[j]), i, j)
                          for i in range(len(sets)) for j in range(i + 1, len(sets)))
        cost = max(cost, value)
        joined = meet(sets[i], sets[j])
        if not joined:
            return cost
        sets = [x for k, x in enumerate(sets) if k not in (i, j)] + [joined]


for bases in ([2, 3], [2, 3, 5], [6, 10, 15], [6, 10, 21], [2, 3, 6], [30, 42, 70, 105]):
    t, where = t_star(bases)
    print(bases, "T* = %.6f" % t, "rho* = %.6f" % rho_star(bases), "attained by", where)

random.seed(20261204)
pool = [n for n in range(2, 400) if set(factor(n)) <= {2, 3, 5, 7, 11}]
tried = strict = three = bad = 0
while tried < 4000:
    bases = random.sample(pool, random.randint(2, 6))
    if set.intersection(*[set(factor(p)) for p in bases]):
        continue
    tried += 1
    s = len(bases)
    t, where = t_star(bases)
    r = rho_star(bases)
    bad += not (s / (s - 1) - 1e-9 <= t <= r + 1e-9 <= 2 + 2e-9)
    strict += t < r - 1e-9
    three += len(where) >= 3
print("random sets", tried, "violations", bad, "with T* < rho*", strict, "best partition has >= 3 blocks", three)
