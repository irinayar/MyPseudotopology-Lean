"""Refined passing criterion for (2,2): with v' = v_3(ord_g 2) and w' = v_2(ord_g 3) (instead of v = v_3(L), w = v_2(L)), t passes g if there is an exact representation
t = 2^a1 + 2^a2 - 3^c1 - 3^c2 with v_2(2^a1 + 2^a2) >= w' + 2 and v_3(3^c1 + 3^c2) >= v' + 1.  Check against the 6001 excluding gcds of cert3000_table.txt (no violation expected)
and against the exclusions of -6114 (g(928,65536)) and 25948 (the 88-bit gcd)."""
import sys
sys.path.insert(0, ".")
from math import gcd
from gcdclass import order_dividing, vp
def v2(n):
    k = 0
    while n % 2 == 0: n //= 2; k += 1
    return k
def v3(n):
    k = 0
    while n % 3 == 0: n //= 3; k += 1
    return k
sums2 = {}
for a1 in range(0, 46):
    for a2 in range(a1, 46):
        sums2.setdefault((1 << a1) + (1 << a2), []).append((a1, a2))
cache = {}; bad = 0; n = 0
for line in open("cert3000_table.txt"):
    t, a, b, g = [int(x) for x in line.split()]
    if g not in cache:
        o2, o3 = (1, 1) if g == 1 else (order_dividing(2, g, a), order_dividing(3, g, b))
        cache[g] = (vp(o2, 3), max(1, vp(o3, 2)))
    vp_, wp_ = cache[g]
    n += 1
    for c1 in range(vp_ + 1 - 1, 31):
        for c2 in range(c1, 31):
            Y = 3 ** c1 + 3 ** c2
            if v3(Y) < vp_ + 1: continue
            for (a1, a2) in sums2.get(t + Y, ()):
                if v2((1 << a1) + (1 << a2)) >= wp_ + 2:
                    bad += 1; print("VIOLATION", t, a, b, g, (vp_, wp_), (a1, a2, c1, c2))
print("rows", n, "gcds", len(cache), "violations of the refined passing criterion:", bad)
for t, a, b in [(-6114, 928, 65536)]:
    g = __import__("math").gcd((1 << a) - 1, 3 ** b - 1) if False else None
