"""2^L - 3^A and Collatz cycles: the least possible number A of odd elements (and of halvings L) of a nontrivial cycle all of whose elements
exceed M0 (for instance because every n <= M0 is known to reach 1).

A cycle with odd elements n_1..n_A, smallest m, and L halvings satisfies prod(3 + 1/n_i) = 2^L, so
    log2(3) < L/A <= log2(3 + 1/m) < log2(3 + 1/M0).
So L/A is a fraction in the open interval (x, y), x = log2 3, y = log2(3 + 1/M0), and A is at least the least denominator of such a fraction,
which is found exactly by the simplest-fraction (Stern-Brocot) recursion on continued fractions, with 200 decimal digits.
Finite computation; the condition is necessary, not sufficient."""
from decimal import Decimal as D, getcontext
from fractions import Fraction

getcontext().prec = 200
LN2 = D(2).ln()


def log2(v):
    return v.ln() / LN2


def simplest(x, y, depth=0):
    """Fraction with the least denominator in the open interval (x, y), 0 < x < y, x and y irrational (Decimal)."""
    fl = int(x)
    if D(fl + 1) < y:
        return Fraction(fl + 1, 1)
    # same integer part: x = fl + 1/X, y = fl + 1/Y' with 1/(y-fl) < 1/(x-fl)
    inner = simplest(1 / (y - fl), 1 / (x - fl), depth + 1)
    return fl + 1 / inner


x = log2(D(3))
print("log2(3) =", str(x)[:40])
for e in (40, 50, 60, 68, 71):
    M0 = D(2) ** e
    y = log2(D(3) + 1 / M0)
    f = simplest(x, y)
    L, A = f.numerator, f.denominator
    assert D(L) / D(A) > x and D(L) / D(A) < y
    print("M0 = 2^%d: least A = %d with L = %d (A + L = %d); L/A - log2(3) = %.3e, interval length %.3e"
          % (e, A, L, A + L, D(L) / D(A) - x, y - x))
