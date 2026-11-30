"""Exact infimum of max_i J_i ||w_i x|| over x with ||t x|| > 1/10, in rational arithmetic.

On each interval between consecutive cusps and domain ends every term is affine, so the maximum is convex
and its minimum is at an end or where two terms are equal."""
from fractions import Fraction as F
from itertools import combinations

TENTH = F(1, 10)


def dist(x):
    r = x - (x.numerator // x.denominator)
    return min(r, 1 - r)


def infimum(w, J, t):
    terms = [(wi, Ji) for wi, Ji in zip(w, J) if Ji]
    cuts = {F(0), F(1)}
    for wi, _ in terms:
        cuts |= {F(k, 2 * abs(wi)) for k in range(2 * abs(wi) + 1)}
    for k in range(abs(t) + 1):
        for e in (TENTH, -TENTH):
            x = (k + e) / abs(t)
            if 0 <= x <= 1:
                cuts.add(x)
    cuts = sorted(cuts)

    def value(x):
        return max((Ji * dist(wi * x) for wi, Ji in terms), default=F(0))

    best = None
    for a, b in zip(cuts, cuts[1:]):
        if dist(t * (a + b) / 2) <= TENTH:
            continue  # the open interval lies outside the domain
        points = [a, b]
        for (u, Ju), (v, Jv) in combinations(terms, 2):
            fa = Ju * dist(u * a) - Jv * dist(v * a)
            fb = Ju * dist(u * b) - Jv * dist(v * b)
            if fa != fb:
                x = a + (b - a) * fa / (fa - fb)
                if a <= x <= b:
                    points.append(x)
        m = min(value(x) for x in points)
        best = m if best is None else min(best, m)
    return best


ROWS = [((2, 3), (1, 1), 1), ((4, 6), (1, 1), 2), ((4, 6), (1, 1), 1), ((-3, 5), (2, 1), -1), ((1, 7), (0, 1), 1)]
for w, J, t in ROWS:
    print("weights", w, "ranges", J, "target", t, "infimum", infimum(w, J, t))
