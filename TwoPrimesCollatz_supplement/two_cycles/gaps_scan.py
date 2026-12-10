"""All cycles with two odd elements of T_q(n)=(qn+1)/2^v and U_q(n)=(qn-1)/2^v for every odd q and every odd L = a + b <= L0 (parallel version
of a2_search.py, with an incremental test of 2^a mod d).  For odd L the only candidates are q = isqrt(2^L) (T_q, d = 2^L - q^2) and
q = isqrt(2^L) + 1 (U_q, d = q^2 - 2^L), q odd and >= 3 (Lemma 3.14 of TwoPrimesVII); a cycle needs d | q + 2^a for some 1 <= a < L/2.
Each hit is verified by running the map.  Usage: python -I gaps_scan.py L0 [workers]"""
import sys
from math import isqrt
from multiprocessing import Pool


def step(q, n, eps):
    x = q * n + eps
    v = (x & -x).bit_length() - 1
    return x >> v, v


def work(L):
    k = (L - 1) // 2
    N = 1 << L
    s = isqrt(N)
    res = []
    cnt = [0, 0]
    for idx, (eps, q) in enumerate(((1, s), (-1, s + 1))):
        if q % 2 == 0 or q < 3:
            continue
        d = eps * (N - q * q)
        if d < 1:
            continue
        cnt[idx] = 1
        t = (-q) % d
        x = 1 % d
        for a in range(1, k + 1):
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
    Ls = list(range(3, L0 + 1, 2))
    Ls.sort(reverse=True)
    nT = nU = 0
    hits = []
    with Pool(W) as p:
        for L, cnt, res in p.imap_unordered(work, Ls, chunksize=8):
            nT += cnt[0]; nU += cnt[1]; hits += res
    hits.sort(key=lambda h: (h[0] != 1, h[2], h[3]))
    print("L0 =", L0, " odd L with candidate q odd >= 3: T_q:", nT, " U_q:", nU)
    print("cycles found (sign, q, L, a, b, d, n1, n2, verified by running the map):")
    for h in hits:
        print("  ", h)
