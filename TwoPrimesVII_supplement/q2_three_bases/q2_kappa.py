"""Critical constants of the stretches for three bases and rational constant targets (Question 2 of TwoPrimesVII).

For bases p_1..p_3 and targets theta_i = r_i/D (constant), a stretch is a set of heights on which the exponents n_i = floor(Y/ln p_i)
are constant; at its left end a, P_i = p_i^(n_i).  The least largest error  m = min_xi max_i || P_i xi - theta_i ||  is the distance
(sup norm) from theta to the closed curve {xi P mod 1}.  It is computed EXACTLY:
  m = min_{k in Z^3} d(theta - k),   d(v) = min_s max_i | v_i + s P'_i |,   P' = P / gcd(P)
(Z^3 modulo the direction P' is a lattice of rank 2; it is reduced by Euclid on the coefficient vector P' and by Gauss reduction;
the closest vector is searched in a window around the Babai point; d is evaluated at the balanced values of s).
The critical constant of the stretch is kappa = e^((R-1) a) m; there is a solution at a height Y of the stretch iff kappa <= C e^(-(R-1)(Y-a)).
Usage: python -I q2_kappa.py "2,3,5" "1/2,1/3,1/5" R Ymax
"""
import sys
from fractions import Fraction
from math import gcd, log, exp


def d_norm(v, P):
    """min over real s of max_i |v_i + s P_i|, exact (P_i > 0)."""
    best = None
    n = len(v)
    for i in range(n):
        for j in range(i + 1, n):
            s = -(v[i] + v[j]) / (P[i] + P[j])
            val = max(abs(v[t] + s * P[t]) for t in range(n))
            if best is None or val < best:
                best = val
    return best


def quotient_basis(P):
    """integer vectors b1, b2 generating Z^3 modulo the direction P (P primitive)."""
    e = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    c = list(P)
    while sum(1 for x in c if x != 0) > 1:
        nz = [t for t in range(3) if c[t] != 0]
        i = max(nz, key=lambda t: abs(c[t]))
        j = min(nz, key=lambda t: abs(c[t]))
        q = c[i] // c[j]
        e[j] = [e[j][t] + q * e[i][t] for t in range(3)]
        c[i] = c[i] - q * c[j]
    t0 = [t for t in range(3) if c[t] != 0][0]
    return [e[t] for t in range(3) if t != t0]


def m_exact(theta, Pfull, window=4):
    g = 0
    for x in Pfull:
        g = gcd(g, x)
    P = [x // g for x in Pfull]
    b1, b2 = quotient_basis(P)
    PP = sum(x * x for x in P)

    def dot(u, v):
        return sum(Fraction(a) * b for a, b in zip(u, v))

    def gram(u, v):
        return dot(u, v) - dot(u, P) * dot(v, P) / PP

    # Gauss reduction in the quotient metric
    for _ in range(10000):
        if gram(b1, b1) > gram(b2, b2):
            b1, b2 = b2, b1
        mu = gram(b1, b2) / gram(b1, b1)
        r = round(mu)
        if r == 0:
            break
        b2 = [b2[t] - r * b1[t] for t in range(3)]
    G11, G12, G22 = gram(b1, b1), gram(b1, b2), gram(b2, b2)
    th = [Fraction(x) for x in theta]
    rhs1 = dot(b1, th) - dot(b1, P) * dot(th, P) / PP
    rhs2 = dot(b2, th) - dot(b2, P) * dot(th, P) / PP
    det = G11 * G22 - G12 * G12
    x1 = (rhs1 * G22 - rhs2 * G12) / det
    x2 = (rhs2 * G11 - rhs1 * G12) / det
    a0, b0 = round(x1), round(x2)
    best = None
    for da in range(-window, window + 1):
        for db in range(-window, window + 1):
            a, b = a0 + da, b0 + db
            v = [th[t] - a * b1[t] - b * b2[t] for t in range(3)]
            val = d_norm(v, P)
            if best is None or val < best:
                best = val
    return best


def stretches(ps, Ymax):
    ev = []
    for i, p in enumerate(ps):
        n = 1
        while n * log(p) <= Ymax:
            ev.append((n * log(p), i, n))
            n += 1
    ev.sort()
    n = [0] * len(ps)
    out = []
    for y, i, nn in ev:
        n[i] = nn
        if all(x >= 1 for x in n):
            out.append((y, tuple(n)))
    return out


def run(ps, theta, R, Ymax):
    res = []
    for a, n in stretches(ps, Ymax):
        P = [p ** k for p, k in zip(ps, n)]
        m = m_exact(theta, P)
        res.append((a, n, m, exp((R - 1) * a) * float(m)))
    return res


if __name__ == "__main__":
    ps = [int(x) for x in sys.argv[1].split(",")]
    theta = [Fraction(x) for x in sys.argv[2].split(",")]
    R = float(sys.argv[3])
    Ymax = float(sys.argv[4])
    res = run(ps, theta, R, Ymax)
    print("stretches:", len(res))
    ks = [r[3] for r in res]
    ks_sorted = sorted(ks)
    print("kappa: min %.5g  median %.5g  max %.5g" % (ks_sorted[0], ks_sorted[len(ks) // 2], ks_sorted[-1]))
    for cut in (0.05, 0.1, 0.2, 0.5, 1, 2, 5):
        print("  share with kappa <= %g: %.3f" % (cut, sum(1 for k in ks if k <= cut) / len(ks)))
    run_min = []
    cur = float("inf")
    for a, n, m, k in res:
        if k < cur:
            cur = k
            run_min.append((round(a, 3), n, k))
    print("running minima of kappa (a, exponents, kappa):")
    for t in run_min[-12:]:
        print("  ", t)
