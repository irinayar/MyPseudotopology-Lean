"""Second program for streamB.py (different structure).  Usage: streamC.py g o2 o3 t part nparts
A_t: exact set of x = 2^n1 + 2^n2 mod g (n1<=n2 in one period from 64) with 2^n1+2^n2 = t mod 3^(v+1); each power by pow().
B side: m = 64 + r + 2^w*s, r = m mod 2^w fixes 3^m mod 2^(w+2); classes (r1, r2) with 3^r1+3^r2 = -t mod 2^(w+2); the stream over s1 is split by s1 mod nparts.
Passes (hit) iff some y1 + y2 + t in A (mod g) for ordered s1, s2 (superset of unordered pairs: same verdict)."""
import sys, time
from math import gcd

def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p; k += 1
    return k

g, o2, o3, t, part, nparts = [int(a) for a in sys.argv[1:7]]
L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
v, w = vp(L, 3), vp(L, 2)
q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
P2 = o2 * (2 * 3 ** v) // gcd(o2, 2 * 3 ** v)
P3 = o3 * 2 ** w // gcd(o3, 2 ** w)
T0 = time.time()
pw = [pow(2, 64 + i, g) for i in range(P2)]
cl = [pow(2, 64 + i, q3) for i in range(P2)]
buck = {}
for i, c in enumerate(cl):
    buck.setdefault(c, []).append(i)
A = set()
for i in range(P2):
    for j in buck.get((t - cl[i]) % q3, ()):
        if j >= i:
            A.add((pw[i] + pw[j]) % g)
del pw, cl, buck
Q = 2 ** w
S = P3 // Q
step = pow(3, Q, g)
base = [pow(3, 64 + r, g) for r in range(Q)]
c3 = [pow(3, 64 + r, q2) for r in range(Q)]
ys = []
for r in range(Q):
    lst = []
    y = base[r]
    for s in range(S):
        lst.append(y); y = y * step % g
    ys.append(lst) if False else None
    ys.append(None)
    ys[r] = lst
hits = 0; pairs = 0
for r1 in range(Q):
    for r2 in range(r1, Q):
        if (c3[r1] + c3[r2] + t) % q2:
            continue
        l1, l2 = ys[r1], ys[r2]
        for s1 in range(part, S, nparts):
            u = l1[s1] + t
            pairs += len(l2)
            if not A.isdisjoint([(u + y2) % g for y2 in l2]):
                hits += 1
                break
        if hits:
            break
    if hits:
        break
print("g", g, "v,w", v, w, "t", t, "part", part, "/", nparts, "|A_t|", len(A), "pairs", pairs, "hits", hits,
      "-> HIT (passes)" if hits else "-> no hit in this part", "%.0f s" % (time.time() - T0), flush=True)
