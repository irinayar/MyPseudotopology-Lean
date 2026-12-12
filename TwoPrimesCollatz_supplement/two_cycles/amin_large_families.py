"""Which odd q have A_min(q) > 0.1 q?  For each such q (q >= 100) print the distance to the nearest power 2^m and to the nearest 2^(m+1/2),
and count how many lie within 8 of 2^m or within 3 of 2^(m+1/2).  Usage: python -I amin_large_families.py FILE   (FILE = amin_out_Q20001.txt)"""
import re, sys, math
data = {}
for l in open(sys.argv[1]).read().splitlines()[1:]:
    q, aT, LT, aU, LU = map(int, re.match(r"(\d+) \((\d+), (\d+)\) \| \((\d+), (\d+)\)", l).groups()); data[q] = (aT, aU)
for name, idx in (("T", 0), ("U", 1)):
    big = [q for q in data if q >= 100 and data[q][idx] > 0.1 * q]
    near2 = [q for q in big if min(abs(q - 2 ** round(math.log2(q))), 10**9) <= 8]
    nearh = [q for q in big if q not in near2 and abs(q - 2 ** (math.floor(math.log2(q) - 0.5) + 0.5 + (1 if math.log2(q) % 1 > 0.0 and False else 0))) <= 3]
    # nearest half-integer power
    def dh(q):
        m = math.floor(math.log2(q) - 0.5)
        return min(abs(q - 2 ** (m + 0.5)), abs(q - 2 ** (m + 1.5)))
    nearh = [q for q in big if q not in near2 and dh(q) <= 3]
    other = [q for q in big if q not in near2 and q not in nearh]
    print(name, "count with A_min >", "0.1q:", len(big), "| within 8 of a power of 2:", len(near2), "| within 3 of 2^(m+1/2) (not the first):", len(nearh), "| other:", len(other), other[:20])
