# First failing rank J(D) of the naive rank formula (TwoPrimes VIII, Section 3), chunked version.
# J(D) = D - max over extra pairs (h <= D) of floor(sqrt t), from Theorem rankclass (r = 1 witnesses only;
# r >= 2 witnesses add nothing by the covering lemma).  Validated against brute force for D <= 160.
import sys
import numpy as np
from math import isqrt

def isqrt_arr(t):
    s = np.sqrt(t.astype(np.float64)).astype(np.int64)
    s = np.where(s * s > t, s - 1, s)
    s = np.where((s + 1) * (s + 1) <= t, s + 1, s)
    return s

def process(G, N, b, c):
    n = b * c
    for e in (1, -1):
        h = n - e
        ok = (h >= 3) & (h <= N) & (b + c <= h)
        hh = h[ok]; cc = c[ok]
        t = hh * (hh - b - cc + 1) + min(0, e)
        ok2 = t >= 1
        hh = hh[ok2]; t = t[ok2]
        s = isqrt_arr(t + 1)
        notsq = s * s != t + 1
        hh = hh[notsq]; t = t[notsq]
        g = isqrt_arr(t)
        G[hh] = np.maximum(G[hh], g.astype(np.int32))

def best_g(N):
    """G[h] = max floor(sqrt t) over r=1 witnesses of height h, for 3 <= h <= N; 0 if none."""
    G = np.zeros(N + 2, dtype=np.int32)
    bmax = isqrt(N + 1) + 1
    CH = 2000000
    for b in range(1, bmax + 1):
        cmax = (N + 1) // b
        if cmax < b:
            break
        for c0 in range(b, cmax + 1, CH):
            c = np.arange(c0, min(cmax, c0 + CH - 1) + 1, dtype=np.int64)
            process(G, N, b, c)
    return G

def J_all(N):
    G = best_g(N)
    run = np.maximum.accumulate(G).astype(np.int64)
    D = np.arange(N + 2, dtype=np.int64)
    return D - run  # valid for D >= 5

def J_brute(D):
    P = set(u * v for u in range(1, D + 1) for v in range(u, D + 1))
    L = sorted((t for t in P if t + 1 in P), reverse=True)
    for j in range(1, D - 1):
        if L[j - 1] != (D - j) ** 2 - 1:
            return j
    return None

if __name__ == "__main__":
    mode = sys.argv[1]
    N = int(sys.argv[2])
    if mode == "validate":
        J = J_all(N)
        bad = 0
        for D in range(5, N + 1):
            jb = J_brute(D)
            if jb != J[D]:
                bad += 1; print("MISMATCH", D, jb, J[D])
        print("validated D=5..%d, mismatches %d" % (N, bad))
    else:
        J = J_all(N)
        np.save(sys.argv[3], J.astype(np.int32))
        print("saved", N)
