"""(k,l), one t: moduli M' = p*r (r = 1 allowed), p a deep prime, r a prime prime to 6 (r <= RMAX), tested with the
reduced test of Remark IV.5.28 (limits_kl.test).  A prime p is deep for t when every exact representation
t = 2^{a_1}+...+2^{a_k} - 3^{c_1}-...-3^{c_l} (exponents a <= 60, c <= 39) has min a <= w+1 or min c <= v for M' = p
would fail, i.e. when (w, v) of p allows an exclusion (Proposition IV.5.27).  Products inherit w and v of p or more.
Usage: python -I kl_comp_gen.py K L T PMAX RMAX WORKERS
Prints one line per tested modulus; stops at the first exclusion.
"""
import itertools, os, sys, time
from math import gcd
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from limits_kl import test

K, L_, T, PMAX, RMAX, W = map(int, sys.argv[1:7])


def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def order(g, m):
    x, k = g % m, 1
    while x != 1:
        x = x * g % m
        k += 1
    return k


def isprime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


P2 = [2 ** a for a in range(61)]
P3 = [3 ** c for c in range(40)]
sum2 = {}
for comb in itertools.combinations_with_replacement(range(61), K):
    sum2.setdefault(sum(P2[a] for a in comb), []).append(min(comb))
REPS = set()
for comb in itertools.combinations_with_replacement(range(40), L_):
    s3 = sum(P3[c] for c in comb)
    for ma in sum2.get(T + s3, []):
        REPS.add((ma, min(comb)))


def can_exclude(w, v):
    return all(a < w + 2 or c < v + 1 for (a, c) in REPS)


def wv(m, o2, o3):
    L = o2 * o3 // gcd(o2, o3)
    L = L * 2 // gcd(L, 2)
    return vp(L, 2), vp(L, 3)


def work(args):
    p, r = args
    M = p * r
    t0 = time.time()
    ex = test(M, [T], K, L_)
    return p, r, M, bool(ex), time.time() - t0


if __name__ == "__main__":
    print("representations (min a, min c):", sorted(REPS), flush=True)
    deep = []
    for p in range(5, PMAX + 1):
        if p % 2 == 0 or p % 3 == 0 or not isprime(p):
            continue
        o2, o3 = order(2, p), order(3, p)
        w, v = wv(p, o2, o3)
        if can_exclude(w, v):
            deep.append(p)
    print("deep primes", deep, flush=True)
    jobs = [(p, r) for p in deep for r in [1] + [x for x in range(5, RMAX + 1) if x % 2 and x % 3 and isprime(x) and x != p]]
    with Pool(W) as pool:
        for p, r, M, ex, dt in pool.imap(work, jobs):
            print(p, r, M, "EXCLUDES" if ex else "passes", "%.0fs" % dt, flush=True)
            if ex:
                pool.terminate()
                break
