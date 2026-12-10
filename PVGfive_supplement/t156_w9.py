"""(k,l) = (2,2), t = 156 only: among the moduli M' > 120000, M' <= 3e7, dividing gcd(2^a-1, 3^b-1) with a, b <= AB,
that are not listed as done in the run files, test those that can exclude 156 (v >= 6 or w >= 9; Proposition IV.5.27).
Usage: python -I t156_w9.py AB WORKERS RUNFILE ..."""
import os, re, sys, time
from math import gcd
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from limits_kl import test

AB, W = int(sys.argv[1]), int(sys.argv[2])
RUNS = sys.argv[3:]


def strip(n):
    while n % 2 == 0: n //= 2
    while n % 3 == 0: n //= 3
    return n


def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1; n //= p
        p += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f


def divisors(n):
    ds = [1]
    for p, e in factor(n).items():
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return ds


def order(g, m):
    x, k = g % m, 1
    while x != 1:
        x = x * g % m; k += 1
    return k


def vp(n, p):
    k = 0
    while n % p == 0: n //= p; k += 1
    return k


def vw(M):
    o2, o3 = order(2, M), order(3, M)
    L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
    return vp(L, 3), vp(L, 2)


def work(M):
    t0 = time.time()
    return M, test(M, [156], 2, 2), time.time() - t0


if __name__ == "__main__":
    done = set()
    for fn in RUNS:
        for line in open(fn, encoding="utf-8"):
            m = re.match(r"^(\d+) excludes", line)
            if m: done.add(int(m.group(1)))
    gs = set()
    for a in range(1, AB + 1):
        A = 2 ** a - 1
        for b in range(1, AB + 1):
            g = strip(gcd(A, 3 ** b - 1))
            if g > 120000: gs.add(g)
    cand = set()
    for g in gs:
        for d in divisors(g):
            if 120000 < d <= 30000000: cand.add(d)
    rest = sorted(cand - done)
    print("candidates", len(cand), "not done", len(rest), flush=True)
    keep = []
    for M in rest:
        v, w = vw(M)
        if v >= 6 or w >= 9:
            keep.append(M)
    print("not done and able to exclude 156 (v>=6 or w>=9):", len(keep), flush=True)
    with Pool(W) as pool:
        for M, ex, dt in pool.imap_unordered(work, keep):
            print(M, "excludes", ex, "%.0fs" % dt, flush=True)
    print("finished")
