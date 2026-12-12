"""(2,2) test of the gcd g(a,b), computed by modular reduction, for a list of targets, meet-in-the-middle form (loop over the smaller side).  Usage: test22_gcd.py a b t..."""
import sys, time
sys.path.insert(0, ".")
from math import gcd
from gcdclass import order_dividing, vp, cycle, pair_sums_in_class
a, b = int(sys.argv[1]), int(sys.argv[2]); ts = [int(z) for z in sys.argv[3:]]
if b < a:
    m = (1 << a) - 1; r = (pow(3, b, m) - 1) % m
else:
    m = 3 ** b - 1; r = (pow(2, a, m) - 1) % m
g = gcd(m, r) if r else m
o2, o3 = order_dividing(2, g, a), order_dividing(3, g, b)
L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
v, w = vp(L, 3), vp(L, 2)
q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
M = q2 * q3 * g
ca, cb = cycle(2, M), cycle(3, M)
print("g", g, "bits", g.bit_length(), "o2", o2, "o3", o3, "v,w", v, w, "cycles", len(ca), len(cb), flush=True)
cbset, caset = set(cb), set(ca)
for t in ts:
    T0 = time.time()
    nA = len(ca) ** 2 / (2.0 * q3); nB = len(cb) ** 2 / (2.0 * q2)
    hit = False
    if nA * len(cb) <= nB * len(ca):
        A = pair_sums_in_class(ca, q3, t % q3, M)
        for x in A:
            s = (x - t) % M
            for y1 in cb:
                if (s - y1) % M in cbset:
                    hit = True; break
            if hit: break
        mode = "A-loop |A|=%d" % len(A)
    else:
        B = pair_sums_in_class(cb, q2, (-t) % q2, M)
        for yy in B:
            s = (yy + t) % M
            for x1 in ca:
                if (s - x1) % M in caset:
                    hit = True; break
            if hit: break
        mode = "B-loop |B|=%d" % len(B)
    print("  t", t, mode, "->", "passes" if hit else "EXCLUDED", round(time.time() - T0), "s", flush=True)
