"""Random-coset model for the fraction of heights with q(Y) < delta, three bases, D = 1.  Run with python -I.

Model.  On a stretch of constant P = (P1, P2, P3) the integer solutions of t.P = 1 form a coset of the rank-2 lattice
of relations, of covolume |P| (the Euclidean length of P, since gcd(P) = 1).  The coset lies in a plane through
(almost) the origin.  If it behaved like a random coset, it would meet the cube max|t_i| <= T with probability
1 - exp(-lambda), lambda = area(plane section of the cube [-T,T]^3) / |P|.  With T = delta e^{Y/2} and
P_i = e^Y u_i, u_i = p_i^(-frac(Y / ln p_i)), this is lambda = delta^2 area_1(u) / |u|, where area_1 is the area
of the section of [-1,1]^3 by the plane perpendicular to u.  Averaging 1 - exp(-lambda) over Y gives the model value of
"the part of the heights with q < delta", to be compared with the output of unit_target.py.

Usage: python -I random_model_unit.py [YMAX]        (default 1200).  Y runs over 5 < Y < YMAX in steps of 0.001.
"""
import math
import sys

BASES = ((2, 3, 5), (3, 5, 7), (2, 5, 7))
DELTAS = (0.5, 0.2, 0.1, 0.05)


def clip(poly, a, b, c):
    """Keep the part of the polygon with a*x + b*y <= c (Sutherland-Hodgman)."""
    out = []
    n = len(poly)
    for i in range(n):
        p, q = poly[i], poly[(i + 1) % n]
        fp, fq = a * p[0] + b * p[1] - c, a * q[0] + b * q[1] - c
        if fp <= 0:
            out.append(p)
        if (fp < 0 < fq) or (fq < 0 < fp):
            t = fp / (fp - fq)
            out.append((p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])))
    return out


def area(poly):
    s = 0.0
    for i in range(len(poly)):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % len(poly)]
        s += x1 * y2 - x2 * y1
    return abs(s) / 2


def section_area(u):
    """Area of {x in [-1,1]^3 : u.x = 0}: project along the coordinate k with the largest |u_k|."""
    k = max(range(3), key=lambda i: abs(u[i]))
    a, b = [i for i in range(3) if i != k]
    poly = [(-1.0, -1.0), (1.0, -1.0), (1.0, 1.0), (-1.0, 1.0)]
    c = abs(u[k])
    poly = clip(poly, u[a], u[b], c)
    poly = clip(poly, -u[a], -u[b], c)
    norm = math.sqrt(sum(x * x for x in u))
    return area(poly) * norm / abs(u[k])      # projected area times |u| / |u_k|


def selftest():
    assert abs(section_area((1.0, 0.0, 1e-9)) - 4.0) < 1e-6          # plane x_3 = 0: the square, area 4
    # central section perpendicular to (1,1,1) of [-1,1]^3 is a regular hexagon of side sqrt(2): area 3*sqrt(3)
    assert abs(section_area((1.0, 1.0, 1.0)) - 3 * math.sqrt(3)) < 1e-9
    # plane x_1 = x_2 (u = (1,-1,0)): rectangle 2*sqrt(2) by 2
    assert abs(section_area((1.0, -1.0, 1e-12)) - 4 * math.sqrt(2)) < 1e-6


def main():
    ymax = float(sys.argv[1]) if len(sys.argv) > 1 else 1200.0
    selftest()
    print("self test passed")
    for bases in BASES:
        logs = [math.log(p) for p in bases]
        sums = [0.0] * len(DELTAS)
        n = 0
        y = 5.001
        while y < ymax:
            u = [math.exp(-math.modf(y / l)[0] * l) for l in logs]
            ratio = section_area(u) / math.sqrt(sum(x * x for x in u))
            for i, d in enumerate(DELTAS):
                sums[i] += 1.0 - math.exp(-d * d * ratio)
            n += 1
            y += 0.001
        print("bases %s: model part of the heights with q < delta" % (bases,))
        for d, s in zip(DELTAS, sums):
            print("  delta %.2f: %.4f" % (d, s / n))


main()
