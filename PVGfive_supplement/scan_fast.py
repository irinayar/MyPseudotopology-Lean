"""Scan for the four open integers with long 2-adic period: pairs (a,b) with b = 65536 j (j = 1..8) and a <= AMAX, or a = 65536 j and b <= BMAX; gcd computed by modular reduction
(gcd(2^a-1, 3^b-1) = gcd(2^a-1, (3^b mod (2^a-1)) - 1), resp. with the roles exchanged), then the direct test (meet-in-the-middle form) on the integers whose threshold the gcd meets:
  25948: v >= 10 or w >= 16;  -26836: v >= 9 or w >= 17;  -14306: v >= 12 or w >= 18;  -28612: v >= 12 or w >= 19.
Arguments: part, nparts, AMAX, cost limit, time cap."""
import sys, time
from math import gcd
sys.path.insert(0, ".")
from gcdclass import order_dividing, vp, cycle, pair_sums_in_class

part, nparts, AMAX, COSTMAX, TMAX = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5])
T0 = time.time()
VALS = {25948: (10, 16), -26836: (9, 17), -14306: (12, 18), -28612: (12, 19)}
pairs = []
for j in range(1, 9):
    for x in range(1, AMAX + 1):
        pairs.append((x, 65536 * j))
for j in range(1, 9):
    for x in range(1, AMAX + 1):
        pairs.append((65536 * j, x))
pairs = pairs[part::nparts]
seen = set()
n_g = n_cond = n_test = n_skip = 0


def mitm(g, a, b, ca, cb, q3, q2, M, t):
    nA = len(ca) ** 2 / (2.0 * q3)
    nB = len(cb) ** 2 / (2.0 * q2)
    cbset, caset = set(cb), set(ca)
    if nA * len(cb) <= nB * len(ca):
        A = pair_sums_in_class(ca, q3, t % q3, M)
        for x in A:
            s = (x - t) % M
            for y1 in cb:
                if (s - y1) % M in cbset:
                    return False
        return True
    B = pair_sums_in_class(cb, q2, (-t) % q2, M)
    for yy in B:
        s = (yy + t) % M
        for x1 in ca:
            if (s - x1) % M in caset:
                return False
    return True


for (a, b) in pairs:
    if time.time() - T0 > TMAX:
        print("TIMEOUT at", (a, b), flush=True)
        break
    if b >= 65536 and b % 65536 == 0 and a <= AMAX and not (a % 65536 == 0 and a > AMAX):
        m = (1 << a) - 1
        r = (pow(3, b, m) - 1) % m
        g = gcd(m, r) if r else m
    else:
        m = 3 ** b - 1
        r = (pow(2, a, m) - 1) % m
        g = gcd(m, r) if r else m
    if g == 1 or g in seen:
        continue
    seen.add(g)
    n_g += 1
    o2, o3 = order_dividing(2, g, a), order_dividing(3, g, b)
    L = o2 * o3 // gcd(o2, o3)
    L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    ts = [t for t, (vv, ww) in VALS.items() if v >= vv or w >= ww]
    if not ts:
        continue
    n_cond += 1
    q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
    est = min(o2 * o2 / (2.0 * q3) * o3, o3 * o3 / (2.0 * q2) * o2)
    if est > COSTMAX:
        n_skip += 1
        print("SKIP g", g, "a,b", a, b, "ord", o2, o3, "v,w", v, w, "est", int(est), "values", ts, flush=True)
        continue
    M = q2 * q3 * g
    ca, cb = cycle(2, M), cycle(3, M)
    ex = [t for t in ts if mitm(g, a, b, ca, cb, q3, q2, M, t)]
    n_test += 1
    print("g", g, "a,b", a, b, "ord", o2, o3, "v,w", v, w, "values", ts, "excluded", ex, flush=True)
print("done gcds", n_g, "with condition", n_cond, "tested", n_test, "skipped", n_skip, "time", round(time.time() - T0), flush=True)
