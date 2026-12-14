"""Class-restricted direct test of a gcd g for (2,2), general (v, w): the sums A_t of two terms of the cycle of 2^n in the class t mod 3^(v+1) are STORED
(as a set of residues mod g, with the shifts by -g, g, 2g), the pairs of the cycle of 3^m in the class -t mod 2^(w+2) are STREAMED in parts.
t is excluded iff no pair (y1, y2) gives y1 + y2 + t = a mod g with a in A_t.   Part k of K handles the first indices ii = k mod K of every bucket.
Usage: streamB.py g o2 o3 t part nparts"""
import sys, time
from math import gcd


def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def run(g, o2, o3, t, part, nparts):
    L = o2 * o3 // gcd(o2, o3)
    L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
    ord2q3, ord3q2 = 2 * 3 ** v, 2 ** w
    P2 = o2 * ord2q3 // gcd(o2, ord2q3)
    P3 = o3 * ord3q2 // gcd(o3, ord3q2)
    T0 = time.time()
    x, c = pow(2, 64, g), pow(2, 64, q3)
    by = {}
    X = []
    for i in range(P2):
        X.append(x)
        by.setdefault(c, []).append(i)
        x = x * 2 % g
        c = c * 2 % q3
    A = set()
    for cc, idx in by.items():
        pc = (t - cc) % q3
        if pc < cc or pc not in by:
            continue
        jdx = by[pc]
        if pc == cc:
            for ii in range(len(idx)):
                xi = X[idx[ii]]
                for jj in range(ii, len(idx)):
                    A.add((xi + X[idx[jj]]) % g)
        else:
            for i in idx:
                xi = X[i]
                for j in jdx:
                    A.add((xi + X[j]) % g)
    nA = len(A)
    Aext = set()
    for a in A:
        Aext.add(a - g); Aext.add(a); Aext.add(a + g); Aext.add(a + 2 * g)
    del A, X, by
    y, d = pow(3, 64, g), pow(3, 64, q2)
    Yb = {}
    for _ in range(P3):
        Yb.setdefault(d, []).append(y)
        y = y * 3 % g
        d = d * 3 % q2
    hits = 0
    npairs = 0
    for d1 in list(Yb.keys()):
        d2 = (-t - d1) % q2
        if d2 < d1 or d2 not in Yb:
            continue
        l1, l2 = Yb[d1], Yb[d2]
        same = d1 == d2
        for ii in range(part, len(l1), nparts):
            s = l1[ii] + t
            sub = l2[ii:] if same else l2
            npairs += len(sub)
            if not Aext.isdisjoint(map(s.__add__, sub)):
                hits += 1
                break
        if hits:
            break
    return v, w, P2, P3, nA, npairs, hits, time.time() - T0


if __name__ == "__main__":
    g, o2, o3, t, part, nparts = [int(a) for a in sys.argv[1:7]]
    v, w, P2, P3, nA, npairs, hits, sec = run(g, o2, o3, t, part, nparts)
    print("g", g, "v,w", v, w, "P2,P3", P2, P3, "t", t, "part", part, "/", nparts, "|A_t|", nA, "B pairs checked", npairs, "hits", hits,
          "-> HIT (passes)" if hits else "-> no hit in this part", "%.0f s" % sec, flush=True)
