"""Second implementation for one13v.py (different structure): every power 2^n is computed by pow(2, n, g) directly (no stepping), the first n of each class is found by scanning pow(2, 64+e, q3),
the triple sums come from itertools.combinations_with_replacement and are stored as value -> set of classes.  Usage: verify13v.py g o2 o3 TMIN TMAX"""
import sys
from itertools import combinations_with_replacement as cwr
from math import gcd
def vp(n, p):
    k = 0
    while n % p == 0: n //= p; k += 1
    return k
g, o2, o3, T1, T2 = [int(z) for z in sys.argv[1:6]]
L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
v, w = vp(L, 3), vp(L, 2)
q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
O = 2 * 3 ** v
P2 = o2 * O // gcd(o2, O)
P3 = o3 * 2 ** w // gcd(o3, 2 ** w)
first = {}
for e in range(O):
    r = pow(2, 64 + e, q3)
    first.setdefault(r, 64 + e)
ys = [(pow(3, 64 + i, g), pow(3, 64 + i, q2)) for i in range(P3)]
tab = {}
for (p1, p2, p3) in cwr(ys, 3):
    tab.setdefault((p1[0] + p2[0] + p3[0]) % g, set()).add((p1[1] + p2[1] + p3[1]) % q2)
print("g", g, "v,w", v, w, "P2", P2, "P3", P3, "triple table", len(tab), flush=True)
cnt_ex = 0; passing = []
for t in range(T1, T2 + 1):
    if t % 2 == 0: continue
    n0 = first.get(t % q3)
    if n0 is None:
        cnt_ex += 1; continue
    hit = False
    for k in range(P2 // O):
        x = pow(2, n0 + O * k, g)
        cl = tab.get((x - t) % g)
        if cl is not None and ((-t) % q2) in cl:
            hit = True
            break
    if hit: passing.append(t)
    else: cnt_ex += 1
print("odd t in [%d,%d]: excluded %d, passing %d: %s" % (T1, T2, cnt_ex, len(passing), passing), flush=True)
