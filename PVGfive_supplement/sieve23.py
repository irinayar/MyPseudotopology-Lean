"""Profinite sieve for Bohr cluster points of 2^n - 3^m (PVG IV, Proposition prop:onelimit).

A necessary condition for an integer t to be, for every N, in the Bohr closure of
{2^n - 3^m : n, m >= N} is: for every modulus M, t mod M lies in A_M - B_M, where A_M and B_M
are the eventual cycles of the residues of 2^n and 3^m modulo M (the character x -> x/M).
This script sieves the integers t with |t| <= T by all moduli 2 <= M <= MMAX and prints the
survivors and the table (M, number of survivors) at the moduli where the count drops.
Usage: python -I sieve23.py T MMAX [extra moduli ...]
"""
import sys


def cycle(p, M):
    seen = {}
    v = 1 % M
    i = 0
    while v not in seen:
        seen[v] = i
        i += 1
        v = v * p % M
    start = seen[v]
    return [r for r, j in seen.items() if j >= start]


def sieve(alive, moduli, table):
    for M in moduli:
        A = cycle(2, M)
        B = cycle(3, M)
        bm = bytearray(M)
        for y in B:
            bm[y] = 1
        before = len(alive)
        keep = []
        for t in alive:
            tm = t % M
            for x in A:
                if bm[(x - tm) % M]:
                    keep.append(t)
                    break
        alive = keep
        if len(alive) != before:
            table.append((M, len(alive)))
    return alive


def main():
    T = int(sys.argv[1])
    MMAX = int(sys.argv[2])
    extra = [int(a) for a in sys.argv[3:]]
    table = []
    alive = sieve(list(range(-T, T + 1)), range(2, MMAX + 1), table)
    print("table (M, survivors):", table)
    print("survivors after M <=", MMAX, ":", len(alive))
    print(alive)
    if extra:
        t2 = []
        alive2 = sieve(alive, extra, t2)
        print("extra moduli", extra, "table:", t2)
        print("survivors:", len(alive2))
        print(alive2)


if __name__ == "__main__":
    main()
