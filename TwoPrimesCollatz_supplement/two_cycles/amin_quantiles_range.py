"""Empirical quantiles (10,25,50,75,90 per cent) of A_min / sqrt(q) over odd q in a range of an A_min file, for T_q and U_q, to compare with the scaling-limit
quantiles 0.478, 0.755, 1.086, 1.482, 2.145 of the random-interval model (amin_scaling_limit.py).  Usage: python -I amin_quantiles_range.py QLO QHI FILE [FILE ...]"""
import re, sys, math
QLO = int(sys.argv[1]); QHI = int(sys.argv[2]); data = {}
for fn in sys.argv[3:]:
    for l in open(fn).read().splitlines()[1:]:
        q, aT, LT, aU, LU = map(int, re.match(r"(\d+) \((\d+), (\d+)\) \| \((\d+), (\d+)\)", l).groups()); data[q] = (aT, aU)
qs = [q for q in sorted(data) if QLO <= q <= QHI]
print("odd q in [%d, %d]: %d values" % (QLO, QHI, len(qs)))
print("model (scaling limit)      0.478  0.755  1.086  1.482  2.145")
for kind, idx in (("T", 0), ("U", 1)):
    r = sorted(data[q][idx] / math.sqrt(q) for q in qs)
    print("exact %s                    " % kind + "  ".join("%.3f" % r[int(p * (len(r) - 1))] for p in (0.10, 0.25, 0.50, 0.75, 0.90)))
