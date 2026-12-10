"""Sanity check of Theorem A of the Question 2 note: bases 10, 15, 85085 (lambda_12 = 0.5943, lambda_c = 0.1418, 2 lambda_12 - lambda_c = 1.047 > 1),
R = 2 - lambda_12, rational targets (1/2, 1/3, 3/7).  For every stretch up to height 150 the exact least error m_3 of the three bases (q2_kappa.m_exact)
is compared with the exact least error m_2 of the pair {10, 15} (m_2 = ||a th1 - b th2|| / (a + b), a = P_2/g, b = P_1/g).
By the shift argument m_3 = m_2 as soon as 1/(2v) <= m_2, v = gcd(P_1,P_2)/gcd(P_1,P_2,P_3), which holds for all large heights.
Usage: python -I q2_shift_check.py     (run from the folder of q2_kappa.py)
"""
import sys
sys.path.insert(0, ".")
import statistics
from fractions import Fraction as F
from math import log, exp, gcd
from q2_kappa import m_exact, stretches


def lam(ps):
    def fac(n):
        f = {}
        d = 2
        while d * d <= n:
            while n % d == 0:
                f[d] = f.get(d, 0) + 1
                n //= d
            d += 1
        if n > 1:
            f[n] = f.get(n, 0) + 1
        return f
    fs = [fac(p) for p in ps]
    primes = set().union(*[set(f) for f in fs])
    return sum(min(f.get(q, 0) / log(p) for f, p in zip(fs, ps)) * log(q) for q in primes)


ps = (10, 15, 85085)
l12, lc = lam(ps[:2]), lam(ps)
R = 2 - l12
print("lambda_12 %.4f lambda_c %.4f 2*l12-lc %.4f R %.4f" % (l12, lc, 2 * l12 - lc, R))
th = (F(1, 2), F(1, 3), F(3, 7))
rows = []
for a, n in stretches(ps, 150):
    P = [p ** k for p, k in zip(ps, n)]
    m3 = m_exact(th, P)
    g = gcd(P[0], P[1])
    aa, bb = P[1] // g, P[0] // g
    x = aa * th[0] - bb * th[1]
    m2 = abs(x - round(x)) / (aa + bb)
    rows.append((a, n, m2, m3, F(1, 2 * (g // gcd(P[2], g))) / m2 if m2 else None))
exc = [r for r in rows if r[3] != r[2]]
print("stretches", len(rows), "exceptions m3 != m2:", len(exc))
for a, n, m2, m3, ratio in exc:
    print("  exception a=%.2f n=%s m3/m2=%.4f (1/(2v))/m2=%.4f" % (a, n, float(m3 / m2), float(ratio)))
late = [r for r in rows if r[0] > 60]
print("a > 60: stretches %d, exceptions %d" % (len(late), sum(1 for r in late if r[3] != r[2])))
print("kappa (a > 60) deciles:", [round(x, 3) for x in statistics.quantiles([exp((R - 1) * r[0]) * float(r[3]) for r in late], n=10)])
