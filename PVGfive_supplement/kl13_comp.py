"""(k,l) = (1,3), one t: composite moduli M' = p*r (r = 1 allowed), p a prime with v = v_3(L) >= VMIN,
r a prime prime to 6 with r <= RMAX.  Reduced test of Remark IV.5.28, class-restricted:
  2^a = t (mod 3^{v+1}),  3^{s1}+3^{s2}+3^{s3} = -t (mod 2^{w+2}),  2^a - 3^{s1}-3^{s2}-3^{s3} = t (mod M').
Only moduli with q2 = 2^{w+2} <= QMAX are tested (the classes modulo q2 are all built).
Usage: python -I kl13_comp.py T VMIN PMAX RMAX QMAX WORKERS [PMIN [RMIN]]
Prints one line per modulus; stops at the first exclusion.
"""
import os, sys, time
from math import gcd
from multiprocessing import Pool

T, VMIN, PMAX, RMAX, QMAX, W = map(int, sys.argv[1:7])
PMIN = int(sys.argv[7]) if len(sys.argv) > 7 else 5
RMIN = int(sys.argv[8]) if len(sys.argv) > 8 else 5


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


def rot(x, k, m, full):
    k %= m
    return ((x << k) | (x >> (m - k))) & full if k else x


def passes(M):
    o2, o3 = order(2, M), order(3, M)
    L = o2 * o3 // gcd(o2, o3)
    L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
    if q2 > QMAX:
        return None, v, w
    full = (1 << M) - 1
    A = 0
    for r in range(L):
        if pow(2, r, q3) == T % q3:
            A |= 1 << pow(2, r, M)
    pts = set()
    by = {}
    for s in range(L):
        a, c = pow(3, s, M), pow(3, s, q2)
        pts.add((a, c))
        by[c] = by.get(c, 0) | (1 << a)
    P2 = {}
    for c in range(q2):
        acc = 0
        for a, ca in pts:
            b = by.get((c - ca) % q2)
            if b:
                acc |= rot(b, a, M, full)
        P2[c] = acc
    cT = (-T) % q2
    B = 0
    for a, ca in pts:
        b = P2.get((cT - ca) % q2)
        if b:
            B |= rot(b, a, M, full)
    return bool(A & rot(B, T, M, full)), v, w


def work(args):
    p, r = args
    t0 = time.time()
    res, v, w = passes(p * r)
    return p, r, p * r, res, v, w, time.time() - t0


if __name__ == "__main__":
    deep = []
    for p in range(max(5, PMIN), PMAX + 1):
        if p % 2 == 0 or p % 3 == 0 or not isprime(p):
            continue
        if vp(p - 1, 3) >= VMIN:
            deep.append(p)
    print("primes with 3^%d | p-1:" % VMIN, deep, flush=True)
    jobs = [(p, r) for p in deep for r in ([1] if RMIN <= 1 else []) + [x for x in range(max(5, RMIN), RMAX + 1) if x % 2 and x % 3 and isprime(x) and x != p]]
    with Pool(W) as pool:
        for p, r, M, res, v, w, dt in pool.imap_unordered(work, jobs):
            tag = "skipped (q2 too large)" if res is None else ("passes" if res else "EXCLUDES")
            print(p, r, M, "v", v, "w", w, tag, "%.0fs" % dt, flush=True)
            if res is False:
                pool.terminate()
                break
