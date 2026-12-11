import sys, io, contextlib
sys.path.insert(0, ".")
from math import gcd
from test13 import run, vp
from gcdclass import order_dividing, cycle
bad = 0
for (a, b) in [(8, 16), (9, 12), (12, 12), (4, 4), (16, 8)]:
    g = gcd((1 << a) - 1, 3 ** b - 1)
    if g == 1: continue
    o2, o3 = order_dividing(2, g, a), order_dividing(3, g, b)
    L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    M = 2 ** (w + 2) * 3 ** (v + 1) * g
    ca, cb = cycle(2, M), cycle(3, M)
    S3 = {(x - y1 - y2 - y3) % M for x in ca for y1 in cb for y2 in cb for y3 in cb}
    ts = list(range(-99, 100, 2))
    with contextlib.redirect_stdout(io.StringIO()):
        res = run(g, o2, o3, ts)
    for t in ts:
        brute_excl = (t % M) not in S3
        if brute_excl != res[t]:
            bad += 1; print("MISMATCH", g, t, brute_excl, res[t])
    print("g", g, "v,w", v, w, "excluded odd t in [-99,99]:", sum(1 for t in ts if res[t]), "of", len(ts))
print("mismatches", bad)
