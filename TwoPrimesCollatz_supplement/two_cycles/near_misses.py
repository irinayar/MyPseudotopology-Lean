"""Near misses of the two-odd-element cycles: all (L, sign, c) with L odd <= L0, q = isqrt(2^L) (T_q) or +1 (U_q), q odd >= 3, d = |2^L - q^2|, c odd with
bits(d) <= c <= L - 2 and d | 2^c - 1 (the necessary condition of the identity d|N| = 2^c - 1), and whether s = (q + 2^a)/d, a = (L - c)/2, is an integer
(then it is a cycle).  Usage: python -I near_misses.py L0 [workers]"""
import sys
from math import isqrt
from multiprocessing import Pool

def work(L):
    N = 1 << L; s = isqrt(N); out = []
    for eps, q in ((1, s), (-1, s + 1)):
        if q % 2 == 0 or q < 3: continue
        d = eps * (N - q * q)
        if d < 1: continue
        c0 = d.bit_length()
        if c0 % 2 == 0: c0 += 1
        if c0 > L - 2: continue
        x = pow(2, c0, d)
        for c in range(c0, L - 1, 2):
            if x == 1 % d:
                a = (L - c) // 2
                ok = (q + (1 << a)) % d == 0
                out.append((L, eps, c, d if d.bit_length() < 60 else "big(%d bits)" % d.bit_length(), q if q.bit_length() < 40 else None, ok))
            x = (x * 4) % d
    return out

if __name__ == "__main__":
    L0 = int(sys.argv[1]); W = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    res = []
    with Pool(W) as p:
        for r in p.imap_unordered(work, sorted(range(3, L0 + 1, 2), reverse=True), chunksize=8): res += r
    res.sort()
    print("L0 =", L0, "; (L, sign, c, d, q, cycle?) with d | 2^c - 1 and bits(d) <= c <= L-2:", len(res))
    for r in res: print("  ", r)
