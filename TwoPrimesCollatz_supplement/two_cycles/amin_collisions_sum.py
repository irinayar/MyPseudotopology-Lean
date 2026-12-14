"""Summary of amin_collisions_out.txt: for each x the maximum and the root mean square over the octaves of (N - F Q)/sqrt(Q) and of the relative error (n - N - E Q)/(E Q) of the number of collisions.
Usage: python -I amin_collisions_sum.py FILE"""
import re, sys, math
d = {}
for l in open(sys.argv[1]):
    m = re.match(r"k = +(\d+)  x = ([\d.]+)  n = +(\d+)  N = +(\d+)  n - N = +(\d+)   model: F Q = +([\d.]+)  \(N - F Q = +([+-][\d.]+)\)   E Q = +([\d.]+)  \(n - N - E Q = +([+-][\d.]+)\)", l)
    if m: d.setdefault(m.group(2), []).append((int(m.group(1)), float(m.group(7)), float(m.group(8)), float(m.group(9)), int(m.group(5))))
for x, v in d.items():
    r = [abs(a) / 2 ** (k / 2) for k, a, e, c, nn in v]; rr = [abs(c) / e for k, a, e, c, nn in v]
    big = [(k, a, e, c, nn) for k, a, e, c, nn in v if k >= 18]
    print("x = %s  octaves %d..%d:  max |N - F Q|/sqrt(Q) = %.3f  rms = %.3f;   collisions: max relative error |n - N - E Q|/(E Q) = %.3f (k >= 18: %.3f)" %
          (x, v[0][0], v[-1][0], max(r), math.sqrt(sum(t * t for t in r) / len(r)), max(rr), max(abs(c) / e for k, a, e, c, nn in big)))
