"""Fractions just above the proved range: x0 = sqrt(ln 2).  For 0 < eps < sqrt(2) - 1 call a reduced fraction r = p/s (s >= 2) with q = floor(2^r) in [Q, 2Q) and
sqrt(q ln 2) < s <= (1 + eps) sqrt(2^r ln 2) 'new', and 'good' if both Farey parents of p/s (denominators b, d = s - b, b = p^-1 mod s) are <= s/(1+eps)^2.
Claim of the draft (Proposition 'no plateau'): the window of q then contains no fraction of denominator < s, so A^T(q) = s > sqrt(q ln 2), and different good fractions give different q.
This program (a) checks the claim A^T(q) = s exactly (integer powers) for ALL good fractions of an octave, (b) counts the good fractions and compares with the main term
(3 / pi^2) ((1+eps)^2 - 1) (2 (1+eps)^-2 - 1) Q, (c) compares the lower bound  3/pi^2 + that  with the exact fraction of q with A^T(q) <= (1+eps) sqrt(ln 2) sqrt(q).
Usage: python -I amin_no_plateau.py K EPS [EPS ...]"""
import sys, math
from math import gcd
def A_T(q, cap):
    p = 1; p1 = 1
    for A in range(1, cap + 1):
        p *= q; p1 *= q + 1
        if (1 << p.bit_length()) <= p1: return A
    return None
def floor_pow2(p, s):
    v = 2.0 ** (p / s); q = int(v)
    if min(v - q, q + 1 - v) < 1e-6:
        while q ** s > (1 << p): q -= 1
        while (q + 1) ** s <= (1 << p): q += 1
    return q
k = int(sys.argv[1]); epss = [float(v) for v in sys.argv[2:]]; Q = 1 << k
L2 = math.log(2)
for eps in epss:
    good = new = 0; bad_claim = 0; qs = set(); dup = 0
    smax = int((1 + eps) * math.sqrt(2 * Q * L2)) + 2
    for s in range(2, smax + 1):
        for p in range(s * k, s * (k + 1)):
            if gcd(p, s) != 1: continue
            q = floor_pow2(p, s)
            if q < Q or q >= 2 * Q: continue
            r2 = 2.0 ** (p / s)
            if not (s > math.sqrt(q * L2) and s <= (1 + eps) * math.sqrt(r2 * L2)): continue
            new += 1
            b = pow(p, -1, s); d = s - b
            if max(b, d) <= s / (1 + eps) ** 2:
                good += 1
                if q in qs: dup += 1
                qs.add(q)
                if A_T(q, s) != s: bad_claim += 1
    pred = 3 / math.pi ** 2 * ((1 + eps) ** 2 - 1) * (2 * (1 + eps) ** -2 - 1) * Q
    newpred = 3 / math.pi ** 2 * ((1 + eps) ** 2 - 1) * Q
    x = (1 + eps) * math.sqrt(L2)
    cnt = sum(1 for q in range(Q, 2 * Q) if (lambda a: a is not None and a <= x * math.sqrt(q))(A_T(q, int(x * math.sqrt(q)))))
    lb = 3 / math.pi ** 2 * Q + pred
    print("Q = 2^%d eps = %.3f (x = %.4f): new %d (predicted %.1f)  good %d (predicted %.1f)  claim A^T(q) = s violated %d, repeated q %d;  exact count %d >= bound %.1f (ratio %.4f)  [C1 = %.1f]" % (k, eps, x, new, newpred, good, pred, bad_claim, dup, cnt, lb, cnt / lb, 3 * x * x / (math.pi ** 2 * L2) * Q))
