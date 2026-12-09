"""Targeted two-limit search (Lemma IV.5.26 and the exact-value condition).

A modulus M' (prime to 6) can exclude t only if every exact representation t = 2^a+2^b-3^c-3^d (a <= b, c <= d)
has a < w+2 or c < v+1, where v = v_3(L), w = v_2(L), L = lcm(2, ord_{M'} 2, ord_{M'} 3).  (Otherwise t passes M'.)
For NON-squarefree M' in (LO, HI] (prime powers allowed; orders lifted from p to p^e) this program computes v and w from the prime factors, keeps the survivors t that M'
could exclude by this necessary condition, and runs the fast test (two_limits_fast.test) only for those.
Exact representations are searched with a <= b <= 60 and c <= d <= 39.
Usage: python -I two_limits_targeted.py LO HI WORKERS SURVIVORS_FILE
"""
import ast, os, sys, time
from math import gcd
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from two_limits_fast import test

LO, HI, W = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
lines = open(sys.argv[4]).read().splitlines()
SURV = ast.literal_eval(lines[[i for i, l in enumerate(lines) if "survivors" in l][0] + 1])

REPS = {}
for a in range(61):
    for b in range(a, 61):
        s = 2**a + 2**b
        for c in range(40):
            for d in range(c, 40):
                t = s - 3**c - 3**d
                if t in SURV or (-300 <= t <= 300 and False):
                    REPS.setdefault(t, set()).add((a, c))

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


def candidates(M):
    f = factor(M)
    if all(e == 1 for e in f.values()) or 2 in f or 3 in f:
        return None
    L = 2
    for p, e in f.items():
        for g in (2, 3):
            o = order_prime(g, p)
            while pow(g, o, p ** e) != 1:
                o *= p
            L = L * o // gcd(L, o)
    v, w = vp(L, 3), vp(L, 2)
    ts = [t for t in SURV if all(a < w + 2 or c < v + 1 for (a, c) in REPS[t])]
    return ts or None


def work(M):
    ts = candidates(M)
    if not ts:
        return M, None, []
    return M, len(ts), test(M, ts)


if __name__ == "__main__":
    t0 = time.time()
    first, tested = {}, 0
    with Pool(W) as pool:
        for M, nts, ex in pool.imap(work, range(LO + 1, HI + 1), chunksize=16):
            if nts:
                tested += 1
            for t in ex:
                if t not in first:
                    first[t] = M
                    print("EXCL", t, M, "%.0fs" % (time.time() - t0), flush=True)
            if M % 5000 == 0:
                print("at", M, "tested", tested, "%.0fs" % (time.time() - t0), flush=True)
    surv = [t for t in SURV if t not in first]
    print("non-squarefree M' in (%d, %d], tested %d moduli: survivors %d of %d" % (LO, HI, tested, len(surv), len(SURV)))
    print(surv)
    print("excluded:", sorted(first.items()))
