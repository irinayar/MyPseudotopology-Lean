"""Summary of the output of amin_upper_range.py: for each x the counts of the T_q windows and the deviation (count - model)/sqrt(Q) over the octaves, and the
largest and the root-mean-square deviation.  Usage: python -I amin_upper_range_sum.py FILE"""
import re, sys, math
rows = {}
xs = []
for l in open(sys.argv[1]).read().splitlines():
    m = re.match(r"Q = 2\^(\d+)\s+T:\s+(.*)", l)
    if not m: continue
    k = int(m.group(1))
    for x, c, mod, d in re.findall(r"x=([\d.]+) (\d+) \(model ([\d.]+), ([+-][\d.]+)\)", m.group(2)):
        rows.setdefault(x, []).append((k, int(c), float(mod), float(d)))
        if x not in xs: xs.append(x)
print("T_q; deviation = count - model, and deviation / sqrt(Q), octaves Q = 2^k")
for x in xs:
    print("x = %s:  " % x + "  ".join("k=%d %+.1f (%+.2f)" % (k, d, d / math.sqrt(2 ** k)) for k, c, mod, d in rows[x]) +
          "   max |dev|/sqrt(Q) = %.2f, rms = %.2f" % (max(abs(d) / math.sqrt(2 ** k) for k, c, mod, d in rows[x]), math.sqrt(sum((d / math.sqrt(2 ** k)) ** 2 for k, c, mod, d in rows[x]) / len(rows[x]))))
