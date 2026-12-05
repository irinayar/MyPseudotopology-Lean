"""How close the lines (2^n t, 3^m t, 5^k t) mod 1 come to given points of the 3-torus.

P_i = p_i^floor(Y/ln p_i) for the bases 2, 3, 5. For a target theta the quantity
    d(theta) = min over t of max_i || P_i t - theta_i ||
is computed over all m in [0, P_1): with t near (m + theta_1)/P_1 the errors are |d_i + P_i u|
with d_1 = 0 and d_i the signed distance of P_i t_0 - theta_i from the nearest integer, and the least
maximum over u is  max over pairs of |d_i P_j - d_j P_i| / (P_i + P_j).
(This takes the nearest integer at u = 0, which is exact when the minimum is small.)

Targets are 12 pseudo-random points with a fixed seed. Floating point; a test, not part of a proof.
"""
import math
import random

BASES = (2, 3, 5)
HEIGHTS = (6, 8, 10, 12, 14)
TARGETS = 12


def frac_dist(x):
    return x - math.floor(x + 0.5)


def best(P, theta):
    P1, P2, P3 = P
    t1, t2, t3 = theta
    low = 1.0
    s12, s13, s23 = P1 + P2, P1 + P3, P2 + P3
    for m in range(P1):
        t = (m + t1) / P1
        a = frac_dist(P2 * t - t2)
        v = abs(a) * P1 / s12
        if v >= low:
            continue
        b = frac_dist(P3 * t - t3)
        v = max(v, abs(b) * P1 / s13, abs(a * P3 - b * P2) / s23)
        if v < low:
            low = v
    return low


def main():
    rng = random.Random(20261204)
    targets = [(rng.random(), rng.random(), rng.random()) for _ in range(TARGETS)]
    print("bases", BASES, "targets", TARGETS)
    print("  Y        P_1        P_2        P_3   worst d   -ln(worst)/Y   -ln(median)/Y")
    for Y in HEIGHTS:
        P = tuple(p ** int(Y / math.log(p)) for p in BASES)
        values = sorted(best(P, th) for th in targets)
        worst = values[-1]
        med = 0.5 * (values[TARGETS // 2 - 1] + values[TARGETS // 2])
        print("%3d %10d %10d %10d %9.5f %14.3f %15.3f"
              % (Y, P[0], P[1], P[2], worst, -math.log(worst) / Y, -math.log(med) / Y))


main()
