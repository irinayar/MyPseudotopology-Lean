import sys
sys.path.insert(0, ".")
from math import gcd
from gcdclass import order_dividing, vp
rows = []
for j in (18, 36, 54):
    for jj in range(1, 9):
        a, b = 2187 * j, 39366 * jj
        m = 3 ** b - 1
        r = (pow(2, a, m) - 1) % m
        g = gcd(m, r) if r else m
        if g == 1: continue
        o2, o3 = order_dividing(2, g, a), order_dividing(3, g, b)
        L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
        v, w = vp(L, 3), vp(L, 2)
        if v < 9: continue
        O = 2 * 3 ** v
        P2 = o2 * O // gcd(o2, O); P3 = o3 * 2 ** w // gcd(o3, 2 ** w)
        nA = P2 * P2 / (2.0 * 3 ** (v + 1)); nB = P3 * P3 / (2.0 * 2 ** (w + 2))
        lam = nA * nB / g
        cost = min(nA * P3, nB * P2)
        rows.append((cost, lam, a, b, g.bit_length(), v, w, o2, o3, P2, P3))
rows.sort()
for r in rows[:12]:
    print("cost %.3g lambda %.3g a,b %d %d bits %d v,w %d %d ord %d %d P2,P3 %d %d" % r)
