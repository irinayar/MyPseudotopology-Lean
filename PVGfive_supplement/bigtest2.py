"""Second, differently structured check of bigtest.py: exact set of A_t (no hashing), exponents of 3 enumerated as m = r + 2^w * s with r the class modulo 2^w (3^m mod 2^(w+2) depends on r only),
the pairs of the cycle of 2 enumerated by a different loop order.  Usage: bigtest2.py g o2 o3 t.   Excluded iff no n1 <= n2, m1, m2 with 2^n1 + 2^n2 = t + 3^m1 + 3^m2 (mod M)."""
import sys, time
from math import gcd


def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


g, o2, o3, t = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
L = o2 * o3 // gcd(o2, o3)
L = L * 2 // gcd(L, 2)
v, w = vp(L, 3), vp(L, 2)
q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
P2 = o2 * (2 * 3 ** v) // gcd(o2, 2 * 3 ** v)
P3 = o3 * 2 ** w // gcd(o3, 2 ** w)
print("g", g, "v,w", v, w, "P2", P2, "P3", P3, flush=True)
T0 = time.time()
# exact set A_t of x = 2^n1 + 2^n2 mod g, n1, n2 over one period from 64, with 2^n1 + 2^n2 = t mod q3
pw2 = [pow(2, 64 + i, g) for i in range(P2)]
cl2 = [pow(2, 64 + i, q3) for i in range(P2)]
A = set()
for i in range(P2):
    need = (t - cl2[i]) % q3
    xi = pw2[i]
    for j in range(i, P2):
        if cl2[j] == need:
            A.add((xi + pw2[j]) % g)
print("|A_t| (distinct)", len(A), "built", round(time.time() - T0), "s", flush=True)
# 3-side: m = 64 + r + 2^w * s ; classes by r = m mod 2^w  (3^m mod 2^(w+2) depends on m mod 2^w)
Q = 2 ** w
S = P3 // Q                     # number of values of s
step = pow(3, Q, g)             # 3^(2^w) mod g
base = [pow(3, 64 + r, g) for r in range(Q)]
cls = [pow(3, 64 + r, q2) for r in range(Q)]   # 3^(64+r) mod 2^(w+2)
want = (-t) % q2
byc = {}
for r in range(Q):
    byc.setdefault(cls[r], []).append(r)
hit = False
checked = 0
for r1 in range(Q):
    c1 = cls[r1]
    c2 = (want - c1) % q2
    if c2 not in byc:
        continue
    for r2 in byc[c2]:
        if r2 < r1:
            continue
        # all s1, s2:  y1 = base[r1] * step^s1, y2 = base[r2] * step^s2 ;  need  y1 + y2 + t  in A
        ys1 = []
        y = base[r1]
        for s in range(S):
            ys1.append(y)
            y = y * step % g
        ys2 = []
        y = base[r2]
        for s in range(S):
            ys2.append(y)
            y = y * step % g
        for y1 in ys1:
            u = y1 + t
            for y2 in ys2:
                checked += 1
                if (u + y2) % g in A:
                    hit = True
                    break
            if hit:
                break
    if hit:
        break
print("checked ordered class pairs' sums", checked, "hit", hit, "->", "passes" if hit else "EXCLUDED", round(time.time() - T0), "s", flush=True)
