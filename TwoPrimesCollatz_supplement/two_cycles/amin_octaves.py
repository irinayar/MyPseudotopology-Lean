"""The three largest values of A_min^T and A_min^U among the odd q in each octave 2^m < q < 2^(m+1), from the output of amin.py (amin_out_Q20001.txt).
Usage: python -I amin_octaves.py amin_out_Q20001.txt MMIN MMAX"""
import re, sys, math
data = [tuple(map(int, re.match(r"(\d+) \((\d+), (\d+)\) \| \((\d+), (\d+)\)", l).groups())) for l in open(sys.argv[1]).read().splitlines()[1:]]
for m in range(int(sys.argv[2]), int(sys.argv[3]) + 1):
    lo, hi = 2 ** m, 2 ** (m + 1)
    seg = [d for d in data if lo < d[0] < hi]
    tT = sorted(seg, key=lambda d: -d[1])[:3]; tU = sorted(seg, key=lambda d: -d[3])[:3]
    print("m=%d: T_q" % m, [(d[0], d[1], round(d[1] / d[0], 3)) for d in tT], "| U_q", [(d[0], d[3], round(d[3] / d[0], 3)) for d in tU])
