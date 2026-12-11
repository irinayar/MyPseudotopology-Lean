"""Gcds g(a,b) with a = 3^E * j (E = 9,10), b <= BMAX, with own v >= E (so that the class 2^n = t mod 3^(v+1) is a single element) and a small cycle of 3 (for the (1,3) pair table)."""
import sys, time
sys.path.insert(0, ".")
from math import gcd
from gcdclass import order_dividing, vp
BMAX, JMAX = int(sys.argv[1]), int(sys.argv[2])
T0 = time.time(); seen = set(); out = []
for E in (9, 10, 11):
    for j in range(1, JMAX + 1):
        a = 3 ** E * j
        for b in range(1, BMAX + 1):
            m = 3 ** b - 1
            r = (pow(2, a, m) - 1) % m
            g = gcd(m, r) if r else m
            if g == 1 or g in seen: continue
            seen.add(g)
            o2, o3 = order_dividing(2, g, a), order_dividing(3, g, b)
            L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
            v, w = vp(L, 3), vp(L, 2)
            if v >= 9:
                P3 = o3 * 2 ** w // gcd(o3, 2 ** w)
                out.append((P3, v, w, g, a, b, o2, o3))
out.sort()
print("time", round(time.time() - T0), "candidates", len(out))
for P3, v, w, g, a, b, o2, o3 in out[:25]:
    print("P3", P3, "v,w", v, w, "g", g, "bits", g.bit_length(), "a,b", a, b, "ord", o2, o3)
