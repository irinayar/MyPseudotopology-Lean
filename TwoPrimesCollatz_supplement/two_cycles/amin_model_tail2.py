"""Tail test of the random-interval model on an extended range: expected number of odd q in [QLO, QHI] with A_min > c q, i.e. the sum over q of G(floor(c q), l_q),
against the exact count.  G(N, l) = sum over coprime (b, d), b, d <= N, b + d > N of max(0, 1/(bd) - l)  (Lemma 3.19).
Fast form: by symmetry G = 2 * sum over b < d; when 1/l < N^2/4 a pair b < d contributes only if b (N + 1 - b) <= b d < 1/l, which stops the loop on b early.
Usage: python -I amin_model_tail2.py QLO QHI FILE [FILE ...]   (files in the format of amin.py; every odd q of [QLO, QHI] must occur)"""
import re, sys, math
from math import gcd
QLO = int(sys.argv[1]); QHI = int(sys.argv[2])
data = {}
for fn in sys.argv[3:]:
    for l in open(fn).read().splitlines()[1:]:
        q, aT, LT, aU, LU = map(int, re.match(r"(\d+) \((\d+), (\d+)\) \| \((\d+), (\d+)\)", l).groups()); data[q] = (aT, aU)
missing = [q for q in range(QLO | 1, QHI + 1, 2) if q not in data]
assert not missing, missing[:5]
def G(N, l):
    if N == 1: return max(0.0, 1.0 - l)      # the single Farey gap of length 1 (pair b = d = 1); the loop below needs N >= 2
    s = 0.0; inv = 1.0 / l
    bmax = N - 1 if inv >= N * N / 4.0 else N
    for b in range(1, bmax + 1):
        if inv < N * N / 4.0 and b * (N + 1 - b) > inv: break
        for d in range(max(b + 1, N + 1 - b), min(N, int(inv / b)) + 1):
            if gcd(b, d) == 1:
                v = 1.0 / (b * d) - l
                if v > 0: s += v
    return 2.0 * s
def Gslow(N, l):
    s = 0.0; inv = 1.0 / l
    for b in range(1, N + 1):
        for d in range(max(1, N + 1 - b), min(N, int(inv / b)) + 1):
            if gcd(b, d) == 1:
                v = 1.0 / (b * d) - l
                if v > 0: s += v
    return s
for N in range(1, 51):
    for l in (0.0001, 0.01, 0.04, 0.2, 0.7):
        assert abs(G(N, l) - Gslow(N, l)) < 1e-12, (N, l)
print("fast G equals the direct sum for N = 1..50 and l = 0.0001, 0.01, 0.04, 0.2, 0.7 (250 cases)")
print("range odd q in [%d, %d]" % (QLO, QHI))
for c in (0.10, 0.15, 0.20):
    for kind, idx in (("T", 0), ("U", 1)):
        exp = 0.0; obs = 0
        for q in range(QLO | 1, QHI + 1, 2):
            N = int(c * q)
            l = math.log2(1 + 1.0 / q) if kind == "T" else math.log2(q / (q - 1.0))
            exp += G(N, l)
            if data[q][idx] > N: obs += 1
        print("c = %.2f  %s: model expected %.1f   exact count %d   deviation %+.2f Poisson s.d." % (c, kind, exp, obs, (obs - exp) / math.sqrt(exp)))
