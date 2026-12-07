"""Full pipeline for |t| <= T, for the differences (sign -1) or the sums (sign +1) of 2^n and 3^m:
stage 1: all moduli 2..MMAX; stage 2: M = 2^j 3^i p for primes p <= P2; stage 3: primes p <= P3 with p-1
divisible by 2^9 or 3^7.  Every exclusion is rechecked with the full cycles when lambda(M) <= CAP.
Usage: python full_pipeline.py SIGN T MMAX P2 P3
"""
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from sieve23 import cycle
from sieve23_targeted import primes_upto, v
import sieve23_targeted as td
import sieve23_sums as ts


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def main():
    sign, T, MMAX, P2, P3 = (int(a) for a in sys.argv[1:6])
    test = td.test if sign < 0 else ts.test
    alive = list(range(-T, T + 1))
    for M in range(2, MMAX + 1):
        A = cycle(2, M)
        bm = bytearray(M)
        for y in cycle(3, M):
            bm[y] = 1
        keep = []
        for t in alive:
            tm = t % M
            for x in A:
                if bm[((x - tm) if sign < 0 else (tm - x)) % M]:
                    keep.append(t)
                    break
        alive = keep
    print("stage 1 survivors:", len(alive), alive, flush=True)
    ps = [p for p in primes_upto(P2) if p > 3]
    left = []
    for t in alive:
        for p in ps:
            ok, _ = test(t, p)
            if not ok:
                break
        else:
            left.append(t)
    print("stage 2 left:", left, flush=True)
    cands = set()
    for step in (2 ** 9, 3 ** 7):
        k = 1
        while k * step + 1 <= P3:
            if is_prime(k * step + 1):
                cands.add(k * step + 1)
            k += 1
    cands = sorted(cands)
    final = []
    for t in left:
        for p in cands:
            ok, (j, i) = test(t, p)
            if not ok:
                print(t, "excluded by p=%d M=2^%d 3^%d p" % (p, j, i), flush=True)
                break
        else:
            final.append(t)
    print("final survivors:", final, flush=True)


if __name__ == "__main__":
    main()
