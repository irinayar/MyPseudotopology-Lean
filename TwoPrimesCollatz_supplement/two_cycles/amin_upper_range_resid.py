"""Residuals (count - F(x) 2^k) of the exact counts of amin_upper_range_out.txt (T_q lines) against the model with F(x) from the accurate quadrature of amin_scaling_limit_gl.py,
and their size relative to sqrt(2^k) (maximum and root mean square over the octaves).  Usage: python -I amin_upper_range_resid.py FILE"""
import re, sys, math
sys.path.insert(0, ".")
from amin_scaling_limit_gl import F
rows = {}
for l in open(sys.argv[1]).read().splitlines():
    m = re.match(r"Q = 2\^(\d+)\s+T:\s+(.*)", l)
    if m:
        for x, c in re.findall(r"x=([\d.]+) (\d+) \(", m.group(2)): rows.setdefault(float(x), []).append((int(m.group(1)), int(c)))
for x, lst in rows.items():
    fx = F(x)
    res = [(k, c - fx * 2 ** k) for k, c in lst]
    rel = [r / math.sqrt(2 ** k) for k, r in res]
    print("x = %.2f  F = %.6f:  " % (x, fx) + "  ".join("k=%d %+.1f" % (k, r) for k, r in res) + "   max|res|/sqrt(Q) = %.2f  rms = %.2f" % (max(abs(v) for v in rel), math.sqrt(sum(v * v for v in rel) / len(rel))))
