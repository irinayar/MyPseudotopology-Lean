import itertools, sys
sys.path.insert(0, ".")
import four_bases as fb
bad = 0
for bases in ((2, 3, 5, 7), (3, 4, 5, 7)):
    for y in range(3, 11):
        import math
        P = [b ** int(y / math.log(b)) for b in bases]
        h = fb.shortest_sup(P)
        # brute force over all vectors with max-norm <= h
        best = None
        rng = range(-h, h + 1)
        for r in itertools.product(rng, repeat=3):
            s = -(r[0] * P[0] + r[1] * P[1] + r[2] * P[2])
            if s % P[3] == 0:
                r4 = s // P[3]
                v = r + (r4,)
                if any(v) and max(abs(x) for x in v) <= h:
                    m = max(abs(x) for x in v)
                    best = m if best is None else min(best, m)
        smaller = None
        for hh in range(1, h):
            found = False
            rng2 = range(-hh, hh + 1)
            for r in itertools.product(rng2, repeat=3):
                s = -(r[0] * P[0] + r[1] * P[1] + r[2] * P[2])
                if s % P[3] == 0 and any(r + (s // P[3],)) and max(abs(s // P[3]), *map(abs, r)) <= hh:
                    found = True
                    break
            if found:
                smaller = hh
                break
        if best != h or smaller is not None:
            bad += 1
            print("MISMATCH", bases, y, P, h, best, smaller)
print("self test:", "all agree with brute force" if not bad else "%d mismatches" % bad)
