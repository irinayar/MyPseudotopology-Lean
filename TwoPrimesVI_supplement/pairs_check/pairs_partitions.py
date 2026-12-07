"""All 203 partitions of the six bases of Section 5.5 (TwoPrimesVI): E_R(Q) = sum_B lambda(B) - (|Q|-1) R, lambda(B) = sum_q ln q * min_{i in B} v_q(p_i)/ln p_i.
Check of Lemma pairsmax: for 2 - lambda(A_1) < R < (l1+l2+l3)/2 the three pairs are the only maximiser, with value E = l1+l2+l3-2R."""
import math
import sys

bases = [1250, 1875, 4802, 7203, 29282, 43923]
primes = [2, 3, 5, 7, 11]


def val(n, q):
    k = 0
    while n % q == 0:
        n //= q
        k += 1
    return k


def lam(B):
    s = 0.0
    for q in primes:
        s += math.log(q) * min(val(bases[i], q) / math.log(bases[i]) for i in B)
    return s


def partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for p in partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p


parts = list(partitions(list(range(6))))
print("partitions:", len(parts))
cache = {}


def L(B):
    k = tuple(B)
    if k not in cache:
        cache[k] = lam(B)
    return cache[k]


pairs = [[0, 1], [2, 3], [4, 5]]
l = [L(p) for p in pairs]
lo, hi = 2 - l[0], sum(l) / 2
print("lambda of the pairs:", l, " R range:", lo, hi)
worst = 1e9
for step in range(1, 100):
    R = lo + (hi - lo) * step / 100
    vals = sorted(((sum(L(B) for B in P) - (len(P) - 1) * R, P) for P in parts), key=lambda x: -x[0])
    best, second = vals[0], vals[1]
    ok = sorted(map(sorted, best[1])) == pairs
    gap = best[0] - second[0]
    worst = min(worst, gap)
    if not ok:
        print("FAIL at R =", R, best)
        sys.exit(1)
print("three pairs are the unique maximiser at 99 values of R in the range; the smallest gap to the second best is", worst)
