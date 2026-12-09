"""Filtered search for k limits of 2^n and l limits of 3^m (Remark IV.5.28 with Proposition IV.5.27).

M' can exclude t only if every exact representation t = 2^{a_1}+...+2^{a_k} - 3^{c_1}-...-3^{c_l} has
min(a_i) <= w+1 or min(c_j) <= v.  For all M' in (LO, HI] prime to 6 (squarefree or not; orders modulo p^e lifted
from those modulo p) this program computes v and w, keeps the t that M' could exclude, and runs the reduced test
(limits_kl.test) for those.  Representations are searched with exponents a <= 60, c <= 39.
Usage: python -I kl_targeted.py K L LO HI WORKERS t1,t2,...
"""
import itertools, os, sys, time
from math import gcd
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from limits_kl import test
from two_limits_fast import pairsums, rot

K, L_, LO, HI, W = map(int, sys.argv[1:6])
TS = [int(x) for x in sys.argv[6].split(",")]
TSET = set(TS)

P2 = [2**a for a in range(61)]
P3 = [3**c for c in range(40)]
REPS = {t: set() for t in TS}
sum2 = {}
for comb in itertools.combinations_with_replacement(range(61), K):
    s = sum(P2[a] for a in comb)
    sum2.setdefault(s, []).append(min(comb))
for comb in itertools.combinations_with_replacement(range(40), L_):
    s3 = sum(P3[c] for c in comb)
    mc = min(comb)
    for t in TS:
        for ma in sum2.get(t + s3, []):
            REPS[t].add((ma, mc))

spf = list(range(HI + 1))
for i in range(2, int(HI**0.5) + 1):
    if spf[i] == i:
        for j in range(i * i, HI + 1, i):
            if spf[j] == j:
                spf[j] = i


def factor(n):
    f = {}
    while n > 1:
        p = spf[n]; f[p] = f.get(p, 0) + 1; n //= p
    return f


def order_prime(g, p):
    o = p - 1
    for q in factor(p - 1):
        while o % q == 0 and pow(g, o // q, p) == 1:
            o //= q
    return o


def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p; k += 1
    return k


def work(M):
    f = factor(M)
    if 2 in f or 3 in f:
        return M, None, []
    L = 2
    for p, e in f.items():
        for g in (2, 3):
            o = order_prime(g, p)
            while pow(g, o, p ** e) != 1:
                o *= p
            L = L * o // gcd(L, o)
    v, w = vp(L, 3), vp(L, 2)
    ts = [t for t in TS if all(a < w + 2 or c < v + 1 for (a, c) in REPS[t])]
    if not ts:
        return M, None, []
    if (K, L_) == (2, 1):
        full = (1 << M) - 1
        q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
        SA = pairsums(2, L, M, q3, {t % q3 for t in ts}, full)
        SB = {}
        for s in range(L):
            d = pow(3, s, q2)
            SB[d] = SB.get(d, 0) | (1 << pow(3, s, M))
        ex = [t for t in ts if not (SA[t % q3] & rot(SB.get((-t) % q2, 0), t, M, full))]
        return M, len(ts), ex
    return M, len(ts), test(M, ts, K, L_)


if __name__ == "__main__":
    print("representations (min a, min c):", {t: sorted(REPS[t]) for t in TS}, flush=True)
    t0 = time.time()
    first, tested = {}, 0
    with Pool(W) as pool:
        for M, nts, ex in pool.imap(work, range(LO + 1, HI + 1), chunksize=16):
            if nts:
                tested += 1
            if M % 20000 == 0:
                print("at", M, "tested", tested, "%.0fs" % (time.time() - t0), flush=True)
            for t in ex:
                if t not in first:
                    first[t] = M
                    print("EXCL", t, M, "%.0fs" % (time.time() - t0), flush=True)
    surv = [t for t in TS if t not in first]
    print("k=%d l=%d, M' in (%d, %d], tested %d moduli: survivors %s" % (K, L_, LO, HI, tested, surv))
    print("excluded:", sorted(first.items()))
