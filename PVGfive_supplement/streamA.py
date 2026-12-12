"""Class-restricted direct test of a gcd g for (2,2) when the BINARY cycle is the long one and the ternary class is small (v = 0, large w).
M = 2^(w+2) * 3 * g (v = 0).  x = 2^n1 + 2^n2 (n >= 64, one period), y = 3^m1 + 3^m2 (m >= 64, one period).
The class modulo 2^(w+2) forces y = -t mod 2^(w+2); it is stored (set B of the values y mod g, unordered pairs).  The class modulo 3 forces x = t mod 3
(parity of n1, n2).  The binary pairs are STREAMED (never stored): for every n1 the values (2^n1 - t + 2^n2) mod g are looked up in B.
t is excluded iff no pair gives x = t + y mod g.
Usage: streamA.py g o2 o3 t part nparts [maxi]   (maxi: stop after that many values of n1, for timing / validation)"""
import sys, time
from math import gcd


def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def run(g, o2, o3, t, part, nparts, maxi=None):
    L = o2 * o3 // gcd(o2, o3)
    L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    assert v == 0, "this script handles v = 0 only"
    q2 = 1 << (w + 2)
    P2 = o2 * 2 // gcd(o2, 2)
    P3 = o3 * (1 << w) // gcd(o3, 1 << w)
    t0 = time.time()
    # ternary side: all m in [64, 64 + P3)
    pw3 = []
    cur = pow(3, 64, g)
    cur2 = pow(3, 64, q2)
    tbl = {}
    for k in range(P3):
        pw3.append(cur)
        tbl[cur2] = k
        cur = cur * 3 % g
        cur2 = cur2 * 3 % q2
    B = set()
    mt = (-t) % q2
    for k1 in range(P3):
        r2 = (mt - pow(3, 64 + k1, q2)) % q2
        k2 = tbl.get(r2)
        if k2 is not None and k2 >= k1:
            y = (pw3[k1] + pw3[k2]) % g
            B.add(y)
            B.add(y + g)
    nB = len(B) // 2
    del tbl, pw3
    # binary side
    P = []
    cur = pow(2, 64, g)
    for n in range(P2):
        P.append(cur)
        cur = cur * 2 % g
    # parity classes (n = 64 + index, so parity of the index = parity of n); 2^n mod 3 = 1 (n even), 2 (n odd)
    tm = t % 3
    # e1 + e2 = t mod 3 with e in {1, 2}: t = 2: (1,1) both even; t = 1: (2,2) both odd; t = 0: opposite parity
    if tm == 2:
        need = lambda p1: p1
    elif tm == 1:
        need = lambda p1: p1 if p1 == 1 else None
    else:
        need = lambda p1: 1 - p1
    E = [P[0::2], P[1::2]]
    hits = []
    count = 0
    ncount = 0
    for i in range(part, P2, nparts):
        if maxi is not None and ncount >= maxi:
            break
        ncount += 1
        p1 = i & 1
        if tm == 1 and p1 == 0:
            continue
        if tm == 2 and p1 == 1:
            continue
        p2 = need(p1) if tm == 0 else p1
        if tm == 0:
            p2 = 1 - p1
        c = (P[i] - t) % g
        # unordered: n2 index >= i with parity p2
        lst = E[p2]
        start = (i - p2 + 1) // 2 if i >= p2 else 0
        if (2 * start + p2) < i:
            start += 1
        sub = lst[start:]
        count += len(sub)
        if not B.isdisjoint(map(c.__add__, sub)):
            for z in sub:
                if (c + z) in B:
                    hits.append((i, (c + z)))
                    break
    return v, w, nB, count, hits, time.time() - t0


if __name__ == "__main__":
    g, o2, o3, t, part, nparts = [int(a) for a in sys.argv[1:7]]
    maxi = int(sys.argv[7]) if len(sys.argv) > 7 else None
    v, w, nB, count, hits, sec = run(g, o2, o3, t, part, nparts, maxi)
    print("g", g, "v,w", v, w, "t", t, "part", part, "/", nparts, "|B|", nB, "binary pairs streamed", count, "hits", len(hits),
          ("-> HIT (passes) " + str(hits[:2])) if hits else "-> no hit in this part", "%.0f s" % sec, flush=True)
