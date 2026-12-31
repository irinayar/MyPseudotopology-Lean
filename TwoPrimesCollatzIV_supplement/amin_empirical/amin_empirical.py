"""Empirical distribution of A_min(q) = least number A of odd elements of a possible cycle of T_q or U_q,
for all odd q in the octave [2^n, 2^(n+1)).
T window: q^A < 2^L <= (q+1)^A  <=>  L/A in (log2 q, log2 (q+1)];   U window: (q-1)^A <= 2^L < q^A <=> L/A in [log2(q-1), log2 q).
A^T(q), A^U(q) = least denominators of such fractions L/A (exact; checked with integers).
We skip q = 2^m +- 1 (endpoint cases, A = 1).
usage: python -I amin_empirical.py n"""
import sys, math
from fractions import Fraction
from decimal import Decimal, getcontext
getcontext().prec = 60
LN2 = Decimal(2).ln()
def log2f(q): return Fraction(str(Decimal(q).ln() / LN2))
def simplest(a, b):
    """smallest-denominator fraction strictly between a<b (Fractions, a>0)"""
    cf = []
    while True:
        fl = a.numerator // a.denominator
        if fl + 1 < b:
            cf.append(fl + 1); break
        cf.append(fl)
        a, b = 1 / (b - fl), 1 / (a - fl)
    p, q = cf[-1], 1
    for c in reversed(cf[:-1]):
        p, q = c * p + q, p
    return p, q   # p/q  (numerator, denominator)
def hit(q, e):
    a_, b_ = (log2f(q), log2f(q + 1)) if e > 0 else (log2f(q - 1), log2f(q))
    L, A = simplest(a_, b_)
    if e > 0: ok = q ** A < (1 << L) <= (q + 1) ** A
    else:     ok = (q - 1) ** A <= (1 << L) < q ** A
    assert ok, (q, e, A, L)
    return A
if __name__ == "__main__":
    n = int(sys.argv[1]); Q = 1 << n
    rows = []
    for q in range(Q + 1, 2 * Q, 2):
        if (q - 1) & (q - 2) == 0 or (q + 1) & q == 0: continue   # q-1 or q+1 a power of 2... (q-1 = 2^m, q+1 = 2^m)
        aT, aU = hit(q, 1), hit(q, -1)
        rows.append((q, aT, aU))
    with open("amin_n%d.csv" % n, "w") as f:
        f.write("q,AT,AU\n")
        for r in rows: f.write("%d,%d,%d\n" % r)
    print("n=%d odd q tested: %d" % (n, len(rows)))
