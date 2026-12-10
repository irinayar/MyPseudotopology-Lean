"""(k,l) = (2,2): moduli M' > LO that divide gcd(2^a-1, 3^b-1) (a, b <= AB) with M' <= MPMAX: small L, so the reduced test is cheap.
Tests the 19 survivors with |t| <= 300 (limits_kl.test).  Usage: python -I smooth22.py LO MPMAX AB WORKERS [RUNFILE ...]   (moduli already listed in the run files are skipped)"""
import os, sys, time
from math import gcd
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from limits_kl import test

LO, MPMAX, AB, W = map(int, sys.argv[1:5])
SKIP = set()
for fn in sys.argv[5:]:
    for line in open(fn, encoding='utf-8'):
        parts = line.split()
        if len(parts) > 1 and parts[0].isdigit() and parts[1] == 'excludes':
            SKIP.add(int(parts[0]))
SURV = [-300, -278, -222, -220, -214, -166, -142, -98, -74, 30, 52, 60, 68, 84, 90, 156, 182, 252, 276]


def strip(n):
    while n % 2 == 0:
        n //= 2
    while n % 3 == 0:
        n //= 3
    return n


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


def divisors(n):
    ds = [1]
    for p, e in factor(n).items():
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return ds


def work(M):
    t0 = time.time()
    return M, test(M, SURV, 2, 2), time.time() - t0


if __name__ == "__main__":
    gs = set()
    for a in range(1, AB + 1):
        A = 2 ** a - 1
        for b in range(1, AB + 1):
            g = strip(gcd(A, 3 ** b - 1))
            if g > LO:
                gs.add(g)
    cand = set()
    for g in gs:
        for d in divisors(g):
            if LO < d <= MPMAX:
                cand.add(d)
    cand = sorted(cand - SKIP)
    print("gcds above", LO, ":", len(gs), "; candidate moduli in (%d, %d]:" % (LO, MPMAX), len(cand), flush=True)
    first = {}
    with Pool(W) as pool:
        for M, ex, dt in pool.imap_unordered(work, cand):
            print(M, "excludes", ex, "%.0fs" % dt, flush=True)
            for t in ex:
                first.setdefault(t, M)
    print("excluded:", sorted(first.items()))
    print("survivors:", [t for t in SURV if t not in first])
