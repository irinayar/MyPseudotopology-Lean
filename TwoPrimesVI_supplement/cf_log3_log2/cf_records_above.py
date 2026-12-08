"""Record minima of A*delta, delta = L ln2 - A ln3 > 0, over the approximations L/A of log2 3 from above (convergents of odd index; the
intermediate fractions between them are never better), using the first 2000 partial quotients (3200 digits): the function c(A) of item (b)
of the question on 2^L - 3^A in TwoPrimesVI, i.e. the least value of A*delta up to A. Finite computation."""
from decimal import Decimal as D, getcontext

getcontext().prec = 3200
L2, L3 = D(2).ln(), D(3).ln()
x = L3 / L2
a, y = [], x
for _ in range(2000):
    q = int(y)
    a.append(q)
    y = 1 / (y - q)
best = None
h0, h1, k0, k1 = 0, 1, 1, 0
for i, q in enumerate(a[:1999]):
    h0, h1 = h1, q * h1 + h0
    k0, k1 = k1, q * k1 + k0
    d = h1 * L2 - k1 * L3
    if d > 0:
        v = k1 * d
        if best is None or v < best:
            best = v
            print("record: convergent index %d, A has %d digits (log10 A = %.2f), next quotient %d, A*delta = %.6e"
                  % (i, len(str(k1)), float(D(k1).log10()), a[i + 1], float(v)))
