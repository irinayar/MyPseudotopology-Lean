"""The sieve of sieve23.py and sieve23_targeted.py for the SUMS 2^n + 3^m.

An integer t that is, for every N, a Bohr cluster point of {2^n + 3^m : n, m >= N} satisfies, for every
modulus M, t mod M in A_M + B_M (eventual cycles of 2^n and 3^m modulo M).
Stage 1: all moduli 2 <= M <= MMAX on |t| <= T.  Stage 2: targeted moduli 2^j 3^i p, p <= PMAX prime,
j = v2(p-1)+3, i = v3(p-1)+2 (mod 2^j: 3^m = t; mod 3^i: 2^n = t; mod p: 2^n + 3^m = t).
Usage: python -I sieve23_sums.py T MMAX PMAX
"""
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from sieve23 import cycle
from sieve23_targeted import primes_upto, v


def stage1(T, MMAX):
    alive = list(range(-T, T + 1))
    table = []
    for M in range(2, MMAX + 1):
        A = cycle(2, M)
        bm = bytearray(M)
        for y in cycle(3, M):
            bm[y] = 1
        before = len(alive)
        keep = []
        for t in alive:
            tm = t % M
            for x in A:
                if bm[(tm - x) % M]:
                    keep.append(t)
                    break
        alive = keep
        if len(alive) != before:
            table.append((M, len(alive)))
    return alive, table


def cls(base, target, mod, period):
    x = 1
    for k in range(period):
        if x == target % mod:
            return k
        x = x * base % mod
    return None


def test(t, p):
    j = v(p - 1, 2) + 3
    i = v(p - 1, 3) + 2
    m0 = cls(3, t, 2 ** j, 2 ** (j - 2))
    n0 = cls(2, t, 3 ** i, 2 * 3 ** (i - 1))
    if m0 is None or n0 is None:
        return False, (j, i)
    A = set()
    x = pow(2, n0, p)
    st = pow(2, 2 * 3 ** (i - 1), p)
    while x not in A:
        A.add(x)
        x = x * st % p
    B = set()
    y = pow(3, m0, p)
    st = pow(3, 2 ** (j - 2), p)
    while y not in B:
        B.add(y)
        y = y * st % p
    tp = t % p
    if len(A) <= len(B):
        ok = any(((tp - x) % p) in B for x in A)
    else:
        ok = any(((tp - y) % p) in A for y in B)
    return ok, (j, i)


def main():
    T, MMAX, PMAX = (int(a) for a in sys.argv[1:4])
    alive, table = stage1(T, MMAX)
    print("stage 1 table:", table, flush=True)
    print("stage 1 survivors:", len(alive), alive, flush=True)
    ps = [p for p in primes_upto(PMAX) if p > 3]
    left = []
    for t in alive:
        killer = None
        for p in ps:
            ok, (j, i) = test(t, p)
            if not ok:
                killer = (p, j, i, (2 ** j) * (3 ** i) * p)
                break
        if killer:
            print(t, "excluded by p=%d j=%d i=%d M=%d" % killer, flush=True)
        else:
            print(t, "survives all p <= %d" % PMAX, flush=True)
            left.append(t)
    print("left:", left)


if __name__ == "__main__":
    main()
