import itertools, math, sys
sys.path.insert(0, ".")
import unit_target_four as u4
bad = 0; n = 0
for bases in ((2, 3, 5, 7), (3, 4, 5, 7)):
    for D in (1, 2, -1, 5):
        for y in range(3, 9):
            P = [b ** int(y / math.log(b)) for b in bases]
            m = u4.least_solution(P, D)
            best = None
            R = range(-m, m + 1)
            for t1 in R:
                for t2 in R:
                    for t3 in R:
                        s = D - t1 * P[0] - t2 * P[1] - t3 * P[2]
                        if s % P[3] == 0:
                            v = max(abs(t1), abs(t2), abs(t3), abs(s // P[3]))
                            if best is None or v < best:
                                best = v
            n += 1
            if best != m:
                bad += 1
                print("MISMATCH", bases, D, y, P, m, best)
print("self test:", n, "cases,", "all agree with brute force" if not bad else "%d mismatches" % bad)
