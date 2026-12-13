"""Monte Carlo of the random-interval model: for each odd q of a range an interval of length l_q = log2(1 + 1/q) (T) or log2(q/(q-1)) (U) is placed at a uniform
random position of R/Z, and the least denominator of a rational in the closed interval is computed exactly (rational arithmetic).  The 10, 25, 50, 75, 90 per cent
quantiles of (least denominator)/sqrt(q) are computed for REP independent repetitions; the output gives their mean and standard deviation over the repetitions,
the sampling error of the quantiles of Table 18 under the model.  Usage: python -I amin_model_mc.py QLO QHI REP SEED"""
import sys, math, random
from fractions import Fraction
def simplest(lo, hi):
    """least-denominator rational in the closed interval [lo, hi], 0 <= lo <= hi (Fractions)"""
    c = -((-lo.numerator) // lo.denominator)          # ceil(lo)
    if c <= hi: return Fraction(c)
    n = lo.numerator // lo.denominator
    r = simplest(1 / (hi - n), 1 / (lo - n))
    return n + 1 / r
QLO, QHI, REP, SEED = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
rnd = random.Random(SEED)
qs = list(range(QLO | 1, QHI + 1, 2))
P = (0.10, 0.25, 0.50, 0.75, 0.90)
stats = {"T": [], "U": []}
for rep in range(REP):
    for kind in ("T", "U"):
        vals = []
        for q in qs:
            l = Fraction(math.log2(1 + 1.0 / q) if kind == "T" else math.log2(q / (q - 1.0)))
            x = Fraction(rnd.getrandbits(64), 1 << 64)
            vals.append(simplest(x, x + l).denominator / math.sqrt(q))
        vals.sort()
        stats[kind].append([vals[int(p * (len(vals) - 1))] for p in P])
print("odd q in [%d, %d]: %d values per repetition, %d repetitions, seed %d" % (QLO, QHI, len(qs), REP, SEED))
print("quantile              " + "  ".join("%6.0f%%" % (100 * p) for p in P))
for kind in ("T", "U"):
    cols = list(zip(*stats[kind]))
    mean = [sum(c) / REP for c in cols]
    sd = [math.sqrt(sum((v - m) ** 2 for v in c) / (REP - 1)) for c, m in zip(cols, mean)]
    print("model mean %s          " % kind + "  ".join("%7.3f" % m for m in mean))
    print("model s.d. %s          " % kind + "  ".join("%7.4f" % s for s in sd))
