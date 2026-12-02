"""Random-coset model for the part of the heights with q(Y) < delta, three and four bases, D = 1.  Run with python -I.

For s bases the solutions of t.P = 1 on a stretch form a coset of the lattice of relations (rank s-1, covolume |P|).  A
random coset meets the cube max|t_i| <= T with probability 1 - exp(-lambda), lambda = (volume of the central section of the
cube [-T,T]^s by the hyperplane perpendicular to P) / |P|.  With T = delta e^(Y/(s-1)) and P_i = e^Y u_i,
u_i = p_i^(-frac(Y / ln p_i)), the section volume is evaluated by the formula
    vol_1(u) / |u| = sum over eps in {-1,1}^s of (prod eps) ((eps.u)_+)^(s-1) / ((s-1)! prod u_i),
(the density at 0 of a sum of independent uniform variables on [-u_i, u_i]; vol_1 is the volume for the cube [-1,1]^s), so that
lambda = delta^(s-1) * that number.  Averaging 1 - exp(-lambda) over Y gives the model value of "the part of the heights with
q < delta".  The self test checks the formula against known sections: s = 2 (a segment), s = 3 (the regular hexagon of the
direction (1,1,1), area 3 sqrt 3, and the square of the direction (1,0,0), area 4) and s = 4 (the direction (1,0,0,0): the
cube [-1,1]^3 of volume 8; the direction (1,1,1,1): the density 2/3 of the sum of four uniform variables on [0,1] at 2 gives
the number 16/3).

Usage: python -I random_model_general.py [YMAX3] [YMAX4]        (defaults 1200 400).  Y runs over 5 < Y < YMAX in steps of 0.001.
"""
import itertools
import math
import sys

BASES = {3: ((2, 3, 5), (3, 5, 7), (2, 5, 7)), 4: ((2, 3, 5, 7), (3, 4, 5, 7), (2, 3, 7, 11))}
DELTAS = (0.5, 0.2, 0.1, 0.05)


def section_over_norm(u):
    """vol_1(u)/|u| for the central section of [-1,1]^s perpendicular to u (all u_i > 0)."""
    s = len(u)
    terms = []
    for eps in itertools.product((1, -1), repeat=s):
        d = sum(e * x for e, x in zip(eps, u))
        if d > 0:
            sign = 1
            for e in eps:
                sign *= e
            terms.append(sign * d ** (s - 1))
    return math.fsum(terms) / (math.factorial(s - 1) * math.prod(u))


def selftest():
    # s = 3: direction (1,1,1): the hexagon of area 3 sqrt 3, |u| = sqrt 3, so the number is 3
    assert abs(section_over_norm((1.0, 1.0, 1.0)) - 3.0) < 1e-12
    # s = 3: direction nearly (1,0,0): the square of area 4, |u| = 1
    assert abs(section_over_norm((1.0, 1e-3, 1e-3)) - 4.0) < 1e-2
    # s = 2: direction (1,1): the segment x_1 = -x_2 in [-1,1]^2 has length 2 sqrt 2, |u| = sqrt 2, so the number is 2
    assert abs(section_over_norm((1.0, 1.0)) - 2.0) < 1e-12
    # s = 4: direction nearly (1,0,0,0): the cube [-1,1]^3 of volume 8, |u| = 1
    assert abs(section_over_norm((1.0, 1e-2, 1e-2, 1e-2)) - 8.0) < 1e-1
    # s = 4: direction (1,1,1,1): the sum of four uniform variables on [-1,1] is 2 * (Irwin-Hall sum) - 4, whose density at 0
    # is (1/2) * (2/3) = 1/3; the volume divided by |u| is 2^4 * (1/3) = 16/3.
    assert abs(section_over_norm((1.0, 1.0, 1.0, 1.0)) - 16.0 / 3.0) < 1e-12


def main():
    ymax = {3: float(sys.argv[1]) if len(sys.argv) > 1 else 1200.0, 4: float(sys.argv[2]) if len(sys.argv) > 2 else 400.0}
    selftest()
    print("self test passed")
    for s in (3, 4):
        for bases in BASES[s]:
            logs = [math.log(p) for p in bases]
            sums = [0.0] * len(DELTAS)
            n = 0
            y = 5.001
            while y < ymax[s]:
                u = [math.exp(-math.modf(y / l)[0] * l) for l in logs]
                c = section_over_norm(u)
                for i, d in enumerate(DELTAS):
                    sums[i] += 1.0 - math.exp(-(d ** (s - 1)) * c)
                n += 1
                y += 0.001
            print("bases %s: model part of the heights with q < delta" % (bases,))
            for d, v in zip(DELTAS, sums):
                print("  delta %.2f: %.4f" % (d, v / n))


main()
