"""Second, independent implementation of the scan of gaps_scan.py, with two filters (F2 halves the work, F1 is vacuous, see below).
For odd L and the two candidates q (T_q: isqrt(2^L); U_q: isqrt(2^L)+1; q odd, >= 3) and d = |2^L - q^2|, a cycle with two odd elements and
gap c = b - a (c odd, L = 2a + c) needs d | 2^c - 1. Hence
  (F1) every prime p | d has odd order of 2 modulo p (the order divides the odd number c), so 2 is a square mod p, so p = +-1 (mod 8);
       a d divisible by a prime p = 3, 5 (mod 8) is discarded (gcd with the product of all such primes below 2^17);
       (observation: this filter removes nothing, because q^2 = 2^L (mod d) with L odd already makes 2 a square modulo every prime p | d, p not dividing q;
       the program counts the survivors to show it)
  (F2) d < 2^c, so c >= bits(d) and a = (L - c)/2 <= (L - bits(d))/2.
The surviving (L, sign) are tested for d | q + 2^a, 1 <= a <= (L - bits(d))/2, by the incremental computation of 2^a mod d; hits verified by running the map.
Usage: python -I gaps_scan2.py L0 [workers]"""
import sys
from math import isqrt, gcd
from multiprocessing import Pool

B = 1 << 17
sieve = bytearray([1]) * (B + 1)
sieve[0] = sieve[1] = 0
for i in range(2, int(B ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
P35 = 1
for p in range(3, B + 1):
    if sieve[p] and p % 8 in (3, 5):
        P35 *= p


def step(q, n, eps):
    x = q * n + eps
    v = (x & -x).bit_length() - 1
    return x >> v, v


def work(L):
    N = 1 << L
    s = isqrt(N)
    res = []
    cnt = [0, 0, 0, 0]          # candidates T, U; survivors of F1 T, U
    for idx, (eps, q) in enumerate(((1, s), (-1, s + 1))):
        if q % 2 == 0 or q < 3:
            continue
        d = eps * (N - q * q)
        if d < 1:
            continue
        cnt[idx] = 1
        if d > 1 and gcd(d, P35) != 1:
            continue
        cnt[2 + idx] = 1
        kmax = (L - d.bit_length()) // 2
        t = (-q) % d
        x = 1 % d
        for a in range(1, kmax + 1):
            x <<= 1
            if x >= d:
                x -= d
            if x == t:
                n1 = (q + (1 << a)) // d
                n2 = (q + (1 << (L - a))) // d
                ok = (n1 != n2 and n1 % 2 == 1 and n2 % 2 == 1 and step(q, n1, eps) == (n2, a) and step(q, n2, eps) == (n1, L - a))
                res.append((eps, q if q.bit_length() < 60 else None, L, a, L - a, d if d.bit_length() < 60 else None, n1 if n1.bit_length() < 80 else None, n2 if n2.bit_length() < 80 else None, ok))
    return L, cnt, res


if __name__ == "__main__":
    L0 = int(sys.argv[1]); W = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    Ls = sorted(range(3, L0 + 1, 2), reverse=True)
    tot = [0, 0, 0, 0]
    hits = []
    with Pool(W) as p:
        for L, cnt, res in p.imap_unordered(work, Ls, chunksize=8):
            tot = [x + y for x, y in zip(tot, cnt)]
            hits += res
    hits.sort(key=lambda h: (h[0] != 1, h[2], h[3]))
    print("L0 =", L0, " candidates T_q:", tot[0], " U_q:", tot[1], "; surviving the filter F1: T_q:", tot[2], " U_q:", tot[3])
    print("cycles found (sign, q, L, a, b, d, n1, n2, verified by running the map):")
    for h in hits:
        print("  ", h)
