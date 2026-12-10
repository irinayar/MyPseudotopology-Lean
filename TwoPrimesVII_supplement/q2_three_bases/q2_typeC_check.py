"""Check of Lemma (the least error, exactly) of the type C subsection of TwoPrimesVIII.
Bases 10, 15, 85085 (lambda_12 = 0.5943, lambda_c = 0.1418, 2 lambda_12 - lambda_c = 1.047 > 1, R = 1 + lambda_12 - lambda_c = 1.4525),
targets theta_1 = theta_2 = 0 and theta_3 = 1/3, 2/7, 1/2.  For every stretch up to height 120 the exact least error m (q2_kappa.m_exact)
is compared with  m = (||v theta_3|| / v) * M / (M + P_3),  v = gcd(P_1,P_2)/gcd(P_1,P_2,P_3),  M = max(P_1,P_2).
Usage: python -I q2_typeC_check.py   (run from the folder of q2_kappa.py)
"""
import sys
sys.path.insert(0, ".")
import statistics
from fractions import Fraction as F
from math import gcd, log, exp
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


def dist(x):
    x = F(x) - round(F(x))
    return abs(x)


ps = (10, 15, 85085)
l12, lc = lam(ps[:2]), lam(ps)
rho = l12 - lc
R = 1 + rho
print("lambda_12 %.4f lambda_c %.4f 2l12-lc %.4f rho' %.4f R %.4f" % (l12, lc, 2 * l12 - lc, rho, R))
for th3 in (F(1, 3), F(2, 7), F(1, 2)):
    th = (F(0), F(0), th3)
    bad = []
    ks = []
    for a, n in stretches(ps, 120):
        P = [p ** k for p, k in zip(ps, n)]
        m = m_exact(th, P)
        g = gcd(P[0], P[1])
        h = gcd(P[2], g)
        v = g // h
        M = max(P[0], P[1])
        mf = dist(v * th3) / v * F(M, M + P[2])
        if m != mf:
            bad.append(round(a, 2))
        if a > 50:
            ks.append(exp((R - 1) * a) * float(m))
    print("theta_3 = %s: stretches %d, formula differs in %d (heights %s); late kappa quintiles %s" %
          (th3, len(stretches(ps, 120)), len(bad), bad, [round(x, 3) for x in statistics.quantiles(ks, n=5)]))
