"""3x-1 map: a new cycle (all elements > M0) has prod(3 - 1/n_i) = 2^L with n_i > M0, so log2(3 - 1/M0) < L/A < log2 3.
The least denominator A of a fraction in that interval, found exactly by the simplest-fraction recursion (200 digits), for several M0.
Necessary condition only (TwoPrimesVI, question on 2^L - 3^A, item (d))."""
from decimal import Decimal as D, getcontext
from fractions import Fraction

getcontext().prec = 200
LN2 = D(2).ln()


def log2(v):
    return v.ln() / LN2


def simplest(x, y):
    fl = int(x)
    if D(fl + 1) < y:
        return Fraction(fl + 1, 1)
    return fl + 1 / simplest(1 / (y - fl), 1 / (x - fl))


x = log2(D(3))
for e in (20, 30, 40, 50, 60, 68):
    lo = log2(D(3) - 1 / D(2) ** e)
    f = simplest(lo, x)
    assert lo < D(f.numerator) / D(f.denominator) < x
    print("M0 = 2^%d: least A = %d, L = %d" % (e, f.denominator, f.numerator))
