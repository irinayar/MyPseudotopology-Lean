import itertools, math, sys
sys.path.insert(0, ".")
import unit_target as ut
bad = 0; n = 0
for bases in ((2, 3, 5), (3, 5, 7), (2, 5, 7)):
    for D in (1, 2, 3, -1, 7):
        for y in range(3, 14):
            P = [b ** int(y / math.log(b)) for b in bases]
            if math.gcd(math.gcd(P[0], P[1]), P[2]) != 1:
                continue
            m = ut.least_solution(P, D)
            # brute force: all t1, t2 with |t| <= m, t3 determined
            best = None
            R = range(-m, m + 1)
            for t1 in R:
                for t2 in R:
                    s = D - t1 * P[0] - t2 * P[1]
                    if s % P[2] == 0:
                        v = max(abs(t1), abs(t2), abs(s // P[2]))
                        if best is None or v < best:
                            best = v
            n += 1
            if best != m:
                bad += 1
                print("MISMATCH", bases, D, y, P, m, best)
print("self test:", n, "cases,", "all agree with brute force" if not bad else "%d mismatches" % bad)
