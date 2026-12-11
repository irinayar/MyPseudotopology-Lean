"""Scan of the gcds g(a,b) with a or b a multiple of 6561 (v >= 8 possible) or of 16384 (w >= 14 possible), a, b <= NMAX,
for the three remaining values -222, -74, 156, with the class-restricted direct test of gcdclass.py.
Only gcds whose own (v,w) satisfy the condition of the exact values of some value are tested:
  -74: v >= 8 or w >= 14;  -222: v >= 9 or w >= 15;  156: v >= 6 or w >= 9.
Arguments: NMAX, part, nparts, cost limit (sum of class sizes), time cap (s)."""
import sys, time
from math import gcd
sys.path.insert(0, ".")
from gcdclass import order_dividing, vp, cycle, pair_sums_in_class

NMAX, part, nparts, COSTMAX, TMAX = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5])
T0 = time.time()
VALS = {-222: (9, 15)}
pairs = set()
mult = [m for m in range(19683, NMAX + 1, 19683)] + [m for m in range(32768, NMAX + 1, 32768)]
for m in mult:
    for x in range(1, NMAX + 1):
        pairs.add((m, x)); pairs.add((x, m))
pairs = sorted(pairs)
pairs = pairs[part::nparts]
P2 = {}
P3 = {}
seen = {}
n_g = n_cond = n_test = n_skip = 0
for (a, b) in pairs:
    if time.time() - T0 > TMAX:
        print("TIMEOUT at", (a, b), flush=True)
        break
    if a not in P2:
        P2[a] = (1 << a) - 1
    if b not in P3:
        P3[b] = 3 ** b - 1
    g = gcd(P2[a], P3[b])
    if g == 1:
        continue
    n_g += 1
    if g in seen:
        continue
    o2, o3 = order_dividing(2, g, a), order_dividing(3, g, b)
    L = o2 * o3 // gcd(o2, o3)
    L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    ts = [t for t, (vv, ww) in VALS.items() if v >= vv or w >= ww]
    seen[g] = 1
    if not ts:
        continue
    n_cond += 1
    q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
    est = o2 * o2 / (2.0 * q3) + o3 * o3 / (2.0 * q2) + o2 + o3
    if est > COSTMAX:
        n_skip += 1
        print("SKIP g", g, "a,b", a, b, "ord", o2, o3, "v,w", v, w, "est", int(est), "values", ts, flush=True)
        continue
    M = 2 ** (w + 2) * 3 ** (v + 1) * g
    ca, cb = cycle(2, M), cycle(3, M)
    ex = []
    for t in ts:
        A = pair_sums_in_class(ca, q3, t % q3, M)
        B = pair_sums_in_class(cb, q2, (-t) % q2, M)
        if not any(((y + t) % M) in A for y in B):
            ex.append(t)
    n_test += 1
    print("g", g, "a,b", a, b, "ord", o2, o3, "v,w", v, w, "cyc", len(ca), len(cb), "values", ts, "excluded", ex, flush=True)
print("done gcds", n_g, "with condition", n_cond, "tested", n_test, "skipped", n_skip, "time", round(time.time() - T0), flush=True)
