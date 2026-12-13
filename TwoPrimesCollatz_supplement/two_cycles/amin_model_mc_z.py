"""Standardized differences (exact quantile - model mean) / model s.d. of the quantiles of A_min / sqrt(q), from the output of amin_model_mc.py (model) and of
amin_quantiles_range.py (exact), for one range.  Usage: python -I amin_model_mc_z.py MC_OUT QUANT_OUT FIRST_LINE_OF_RANGE_IN_QUANT_OUT
(e.g. the heading 'odd q in [20003, 40001]: 10000 values' selects that block of the file QUANT_OUT)"""
import sys
mc = open(sys.argv[1]).read().splitlines()
qt = open(sys.argv[2]).read().splitlines()
i = next(k for k, l in enumerate(qt) if l.startswith(sys.argv[3]))
nums = lambda l: [float(x) for x in l.split()[-5:]]
for kind in ("T", "U"):
    mean = nums(next(l for l in mc if l.startswith("model mean " + kind)))
    sd = nums(next(l for l in mc if l.startswith("model s.d. " + kind)))
    ex = nums(next(l for l in qt[i:i + 5] if l.startswith("exact " + kind)))
    print(mc[0].split(":")[0] + "  " + kind + "  z = " + "  ".join("%+.2f" % ((e - m) / s) for e, m, s in zip(ex, mean, sd)))
