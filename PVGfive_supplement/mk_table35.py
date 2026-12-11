"""Rows of the table of the 35 gcds that exclude every |t| <= 3000 (from cert3000_table.txt)."""
import sys
sys.path.insert(0, ".")
from math import gcd
from gcdclass import order_dividing, vp, cycle

rows = {}
for line in open("cert3000_table.txt"):
    t, a, b, g = [int(x) for x in line.split()]
    rows.setdefault(g, [a, b, 0])
    rows[g][2] += 1
out = []
for g in sorted(rows):
    a, b, n = rows[g]
    if g == 1:
        o2 = o3 = 1
    else:
        o2, o3 = order_dividing(2, g, a), order_dividing(3, g, b)
    L = o2 * o3 // gcd(o2, o3)
    L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    M = 2 ** (w + 2) * 3 ** (v + 1) * g
    ca, cb = cycle(2, M), cycle(3, M)
    out.append((g, a, b, v, w, M, len(ca), len(cb), n))
with open("table35.tex", "w") as f:
    for g, a, b, v, w, M, na, nb, n in out:
        f.write("$%d$ & $(%d,%d)$ & $(%d,%d)$ & $%d,\\,%d$ & $%d$\\\\\n" % (g, a, b, v, w, na, nb, n))
print(len(out), "rows; total t", sum(r[8] for r in out))
