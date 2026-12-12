"""Meet-in-the-middle direct test of the gcds skipped as too large by scan_gen.py.
Excluded iff there are NO x in A_t (sums of two cycle terms of 2, in the class t mod 3^(v+1)) and y1,y2 in the cycle of 3 with x = t + y1 + y2 (mod M)
(the class condition on y1 + y2 is then automatic).  Equivalent form: loop over pairs of the cycle of 3 in the class -t mod 2^(w+2) and look up (t + y1 + y2) in A_t.
The cheaper loop is chosen.  Arguments: part, nparts, time cap.  Reads the SKIP lines of scan_gen3_out_*.txt."""
import sys, re, time, glob
from math import gcd
sys.path.insert(0, ".")
from gcdclass import order_dividing, vp, cycle, pair_sums_in_class

part, nparts, TMAX = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
T0 = time.time()
jobs = {}
for fn in glob.glob("scan_gen3_out_*.txt"):
    for line in open(fn):
        m = re.match(r"SKIP g (\d+) a,b (\d+) (\d+) .* values \[(.*)\]", line)
        if m:
            g, a, b = int(m.group(1)), int(m.group(2)), int(m.group(3))
            ts = [int(x) for x in m.group(4).split(",")]
            jobs[g] = (a, b, ts)
items = sorted(jobs.items(), key=lambda kv: kv[0])[part::nparts]
for g, (a, b, ts) in items:
    if time.time() - T0 > TMAX:
        print("TIMEOUT at g", g, flush=True)
        break
    o2, o3 = order_dividing(2, g, a), order_dividing(3, g, b)
    L = o2 * o3 // gcd(o2, o3)
    L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
    M = q2 * q3 * g
    ca, cb = cycle(2, M), cycle(3, M)
    cbset = set(cb)
    caset = set(ca)
    ex = []
    for t in ts:
        nA = len(ca) ** 2 / (2.0 * q3)
        nB = len(cb) ** 2 / (2.0 * q2)
        if nA * len(cb) <= nB * len(ca):
            # loop over x in A_t, y1 in cycle of 3: y2 = x - t - y1 must be in the cycle of 3
            A = pair_sums_in_class(ca, q3, t % q3, M)
            hit = False
            for x in A:
                s = (x - t) % M
                for y1 in cb:
                    if (s - y1) % M in cbset:
                        hit = True
                        break
                if hit:
                    break
        else:
            # loop over pairs (y1,y2) of the cycle of 3 in the class -t mod 2^(w+2); look up t + y1 + y2 among sums of two cycle terms of 2
            B = pair_sums_in_class(cb, q2, (-t) % q2, M)
            hit = False
            for yy in B:
                s = (yy + t) % M
                for x1 in ca:
                    if (s - x1) % M in caset:
                        hit = True
                        break
                if hit:
                    break
        if not hit:
            ex.append(t)
    print("g", g, "a,b", a, b, "ord", o2, o3, "v,w", v, w, "values", ts, "excluded", ex, round(time.time() - T0), flush=True)
print("done", flush=True)
