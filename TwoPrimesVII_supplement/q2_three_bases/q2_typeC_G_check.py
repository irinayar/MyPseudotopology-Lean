"""Check of Lemma (the critical constant) of the type C subsection of TwoPrimesVIII:
   kappa = e^(rho' a) m = (k/D) G(delta),  G = exp(c.delta) / (1 + exp(min(delta_1,delta_2) - delta_3)),
   c_i = sum_{l: i12(l)=i} ln l * r_{l,i} - sum_{l: i123(l)=i} ln l * r_{l,i},   r_{l,i} = v_l(p_i)/ln p_i.
Bases 10, 15, 85085; theta = (0, 0, theta_3).  For every stretch with a > 40 the exact least error (the formula of the previous lemma,
checked against the exact closest-vector program in q2_typeC_check.py) is compared with the prediction by G.
Usage: python -I q2_typeC_G_check.py     (run from the folder of q2_kappa.py)
"""
import sys
sys.path.insert(0, ".")
from fractions import Fraction as F
from math import gcd, log, exp
from q2_kappa import stretches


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


ps = (10, 15, 85085)
fs = [fac(p) for p in ps]
primes = sorted(set().union(*[set(f) for f in fs]))
r = {(l, i): fs[i].get(l, 0) / log(ps[i]) for l in primes for i in range(3)}


def argmin(l, S):
    return min(S, key=lambda i: r[(l, i)])


c = [0.0, 0.0, 0.0]
l12 = l123 = 0.0
for l in primes:
    i12 = argmin(l, (0, 1))
    i123 = argmin(l, (0, 1, 2))
    c[i12] += log(l) * r[(l, i12)]
    c[i123] -= log(l) * r[(l, i123)]
    l12 += log(l) * r[(l, i12)]
    l123 += log(l) * r[(l, i123)]
rho = l12 - l123
print("lambda_12 %.4f lambda_c %.4f rho' %.4f c = %s" % (l12, l123, rho, [round(x, 4) for x in c]))


def dist(x):
    x = F(x) - round(F(x))
    return abs(x)


worst = 0.0
n_checked = 0
for th3 in (F(1, 3), F(2, 7), F(1, 2)):
    D = th3.denominator
    for a, n in stretches(ps, 160):
        if a <= 40:
            continue
        P = [p ** k for p, k in zip(ps, n)]
        g = gcd(P[0], P[1])
        h = gcd(P[2], g)
        v = g // h
        M = max(P[0], P[1])
        m = dist(v * th3) / v * F(M, M + P[2])
        kappa = exp(rho * a) * float(m)
        delta = [a - k * log(p) for p, k in zip(ps, n)]
        k_int = D * dist(v * th3)
        pred = float(k_int) / D * exp(sum(ci * di for ci, di in zip(c, delta))) / (1 + exp(min(delta[0], delta[1]) - delta[2]))
        if kappa > 0:
            worst = max(worst, abs(pred / kappa - 1))
        elif pred != 0:
            worst = max(worst, 1.0)
        n_checked += 1
print("stretches checked (a > 40, three targets):", n_checked, " largest relative difference |pred/kappa - 1| = %.3g" % worst)
