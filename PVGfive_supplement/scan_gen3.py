"""Scan for the five open integers.  By Proposition 5.27 (exact representations enumerated by prune_five.py) a gcd can exclude
  -6114 only if v >= 12 or w >= 12;  25948: v >= 10 or w >= 16;  -26836: v >= 9 or w >= 17;  -14306: v >= 12 or w >= 18;  -28612: v >= 12 or w >= 19.
Pairs (a,b): a or b one of the multiples listed in SPEC with the other index up to the given bound.  The class-restricted direct test (gcdclass) is applied to the values whose
condition holds for the own (v,w) of the gcd.  Arguments: part, nparts, cost limit, time cap."""
import sys, time
from math import gcd
sys.path.insert(0, ".")
from gcdclass import order_dividing, vp, cycle, pair_sums_in_class

part, nparts, COSTMAX, TMAX = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4])
T0 = time.time()
VALS = {-96932: (10, 12), -92150: (11, 17), -85836: (13, 20), -84060: (9, 18), -80508: (10, 18), -72356: (10, 14), -71530: (12, 19), -66202: (10, 18), -42918: (13, 19), -41142: (9, 18), -32990: (9, 14), -28612: (12, 20), -26836: (9, 18), -14306: (12, 19), 34362: (9, 12), 65314: (9, 17), 77844: (11, 17)}
# (multiple, other index bound)
SPEC = [(4096 * k, 16384) for k in range(1, 5)] + [(19683, 40000), (39366, 40000), (59049, 66000), (65536, 66000), (131072, 140000)]
pairs = set()
for m, nb in SPEC:
    for x in range(1, nb + 1):
        pairs.add((m, x))
        pairs.add((x, m))
pairs = sorted(pairs)[part::nparts]
P2, P3 = {}, {}
seen = set()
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
    seen.add(g)
    o2, o3 = order_dividing(2, g, a), order_dividing(3, g, b)
    L = o2 * o3 // gcd(o2, o3)
    L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    ts = [t for t, (vv, ww) in VALS.items() if v >= vv or w >= ww]
    if not ts:
        continue
    n_cond += 1
    q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
    est = o2 * o2 / (2.0 * q3) + o3 * o3 / (2.0 * q2) + o2 + o3
    if est > COSTMAX:
        n_skip += 1
        print("SKIP g", g, "a,b", a, b, "ord", o2, o3, "v,w", v, w, "est", int(est), "values", ts, flush=True)
        continue
    M = q2 * q3 * g
    ca, cb = cycle(2, M), cycle(3, M)
    ex = []
    for t in ts:
        A = pair_sums_in_class(ca, q3, t % q3, M)
        B = pair_sums_in_class(cb, q2, (-t) % q2, M)
        if not any(((y + t) % M) in A for y in B):
            ex.append(t)
    n_test += 1
    print("g", g, "a,b", a, b, "ord", o2, o3, "v,w", v, w, "values", ts, "excluded", ex, flush=True)
print("done gcds", n_g, "with condition", n_cond, "tested", n_test, "skipped", n_skip, "time", round(time.time() - T0), flush=True)
