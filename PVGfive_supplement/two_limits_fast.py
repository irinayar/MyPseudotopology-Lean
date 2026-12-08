"""Fast form of the reduced two-limit test (Lemma IV.5.26), same conditions as two_limits_reduced.py.

For M' prime to 6: L = lcm(ord_{M'} 2, ord_{M'} 3, 2), v = v_3(L), w = v_2(L), q3 = 3^(v+1), q2 = 2^(w+2).
t passes M' iff there are r1, r2, s1, s2 with
  (a) 2^r1 + 2^r2 - 3^s1 - 3^s2 = t (mod M'),  (b) 2^r1 + 2^r2 = t (mod q3),  (c) 3^s1 + 3^s2 = -t (mod q2).
The exponents run over 0..L-1, which is a full period modulo M'*q3 and M'*q2.
SA_c = { 2^r1 + 2^r2 mod M' : 2^r1 + 2^r2 = c mod q3 } and SB_d likewise for 3 and q2 are bitsets over M';
t passes iff SA_{t mod q3} meets t + SB_{-t mod q2} modulo M'.
Usage: python -I two_limits_fast.py LO HI WORKERS t1,t2,...   (M' in (LO, HI], prime to 6)
"""
import sys, time
from math import gcd
from multiprocessing import Pool


def order(g, m):
    if m == 1:
        return 1
    x, k = g % m, 1
    while x != 1:
        x = x * g % m
        k += 1
    return k


def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def rot(x, k, m, full):
    k %= m
    return ((x << k) | (x >> (m - k))) & full if k else x


def pairsums(g, L, m, q, cls, full):
    """{c: bitset over m of (g^r1 + g^r2) mod m with (g^r1 + g^r2) = c mod q} for c in cls"""
    by = {}
    pts = set()
    for r in range(L):
        a, c = pow(g, r, m), pow(g, r, q)
        pts.add((a, c))
        by[c] = by.get(c, 0) | (1 << a)
    out = {}
    for c in cls:
        s = 0
        for a, ca in pts:
            b = by.get((c - ca) % q)
            if b:
                s |= rot(b, a, m, full)
        out[c] = s
    return out


def test(Mp, ts):
    o2, o3 = order(2, Mp), order(3, Mp)
    L = o2 * o3 // gcd(o2, o3)
    L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
    full = (1 << Mp) - 1
    SA = pairsums(2, L, Mp, q3, {t % q3 for t in ts}, full)
    SB = pairsums(3, L, Mp, q2, {(-t) % q2 for t in ts}, full)
    return [t for t in ts if not (SA[t % q3] & rot(SB[(-t) % q2], t, Mp, full))]


def work(args):
    Mp, ts = args
    return Mp, test(Mp, ts)


if __name__ == "__main__":
    LO, HI, W = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    TS = [int(x) for x in sys.argv[4].split(",")]
    t0 = time.time()
    mps = [m for m in range(LO + 1, HI + 1) if m % 2 and m % 3]
    first = {}
    with Pool(W) as pool:
        for Mp, ex in pool.imap(work, [(m, TS) for m in mps], chunksize=2):
            for t in ex:
                if t not in first:
                    first[t] = Mp
                    print("EXCL", t, Mp, "%.0fs" % (time.time() - t0), flush=True)
            if Mp % 250 < 2:
                print("at", Mp, "%.0fs" % (time.time() - t0), flush=True)
    surv = [t for t in TS if t not in first]
    print("M' in (%d, %d]: survivors %d of %d" % (LO, HI, len(surv), len(TS)))
    print(surv)
    print("excluded:", sorted(first.items()))
