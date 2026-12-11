"""Consistency check of Proposition 5.27 and of the sharper lemma (equal powers of 2) against the 6001-row certificate: for every row (t, a, b, g) the excluding gcd must satisfy
NO exact representation t = 2^a1 + 2^a2 - 3^c1 - 3^c2 with (a1, a2 >= w+2, or a1 = a2 = a >= w+1) and c1, c2 >= v+1."""
import sys
sys.path.insert(0, ".")
from math import gcd
from gcdclass import order_dividing, vp
AM, CM = 45, 30
sums2 = {}
for a1 in range(0, AM + 1):
    for a2 in range(a1, AM + 1):
        sums2.setdefault((1 << a1) + (1 << a2), []).append((a1, a2))
cache = {}
bad = 0; n = 0; eq_used = 0
for line in open("cert3000_table.txt"):
    t, a, b, g = [int(x) for x in line.split()]
    if g not in cache:
        o2, o3 = (1, 1) if g == 1 else (order_dividing(2, g, a), order_dividing(3, g, b))
        L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
        cache[g] = (vp(L, 3), vp(L, 2))
    v, w = cache[g]
    n += 1
    for c1 in range(0, CM + 1):
        for c2 in range(c1, CM + 1):
            if c1 < v + 1: continue
            for (a1, a2) in sums2.get(t + 3 ** c1 + 3 ** c2, ()):
                if (a1 >= w + 2 and a2 >= w + 2):
                    bad += 1; print("VIOLATION Prop 5.27", t, a, b, g, (v, w), (a1, a2, c1, c2))
                elif a1 == a2 and a1 >= w + 1:
                    bad += 1; print("VIOLATION sharper lemma", t, a, b, g, (v, w), (a1, a2, c1, c2))
print("rows", n, "distinct gcds", len(cache), "violations", bad)
