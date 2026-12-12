"""Random-interval model for A_min.  If I is an interval of length l placed at random in [0,1) (mod 1), it contains no fraction of denominator <= N with probability
G(N, l) = sum over coprime pairs (b, d), b, d <= N, b + d > N, of max(0, 1/(b d) - l)   (the gaps of the Farey sequence of order N are 1/(b d)).
For T_q: l = log2(1 + 1/q); for U_q: l = log2(q/(q-1)).  Model CDF: P(A_min <= N) = 1 - G(N, l).  Compared with the exact A_min of amin_out_Q20001.txt for the odd q in
ranges: the mean model CDF over the q of the range at N = the empirical quartiles, and the model median vs the empirical median.  Usage: python -I amin_random_model.py FILE"""
import re, sys, math
from math import gcd
data = {}
for l in open(sys.argv[1]).read().splitlines()[1:]:
    q, aT, LT, aU, LU = map(int, re.match(r"(\d+) \((\d+), (\d+)\) \| \((\d+), (\d+)\)", l).groups()); data[q] = (aT, aU)
NMAX = 300
from bisect import bisect_right
GAPS = {}
for N in range(1, NMAX + 1):
    v = sorted(1.0 / (b * d) for b in range(1, N + 1) for d in range(max(1, N + 1 - b), N + 1) if gcd(b, d) == 1)
    pre = [0.0]
    for x in v: pre.append(pre[-1] + x)
    GAPS[N] = (v, pre)
def G(N, l):
    v, pre = GAPS[N]
    i = bisect_right(v, l)
    return (pre[-1] - pre[i]) - l * (len(v) - i)
def model_cdf(l, Nmax=NMAX):
    out = [0.0]
    for N in range(1, Nmax + 1):
        g = G(N, l)
        out.append(1 - g)
        if g < 1e-6: break
    return out
def quant(cdf, p):
    for N, c in enumerate(cdf):
        if c >= p: return N
    return len(cdf)
ranges = [(101, 199), (201, 399), (401, 699), (701, 999), (1001, 1999), (2001, 4999), (5001, 9999), (10001, 20001)]
print("range  q-range    empirical T quartiles (25,50,75%)   model quartiles   empirical U   model")
for lo, hi in ranges:
    qs = [q for q in data if lo <= q <= hi]
    res = []
    for kind, idx in (("T", 0), ("U", 1)):
        emp = sorted(data[q][idx] for q in qs)
        n = len(emp)
        e = [emp[int(n * p)] for p in (0.25, 0.5, 0.75)]
        # model: average the CDF over a sample of q (every 4th) 
        sample = qs[::max(1, len(qs) // 60)]
        cdfs = []
        for q in sample:
            l = math.log2(1 + 1.0 / q) if kind == "T" else math.log2(q / (q - 1.0))
            cdfs.append(model_cdf(l))
        L = max(len(c) for c in cdfs)
        avg = [sum((c[N] if N < len(c) else 1.0) for c in cdfs) / len(cdfs) for N in range(L)]
        m = [quant(avg, p) for p in (0.25, 0.5, 0.75)]
        res.append((kind, e, m))
    print("%4d-%4d  n=%d  T emp %s model %s | U emp %s model %s" % (lo, hi, len(qs), res[0][1], res[0][2], res[1][1], res[1][2]))
