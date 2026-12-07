"""TwoPrimesVI, question on 2^L - 3^A: partial quotients of ln3/ln2 and A|L ln2 - A ln3| at the convergents L/A (120 decimal digits)."""
from decimal import Decimal as D, getcontext

getcontext().prec = 120
x = D(3).ln() / D(2).ln()
a, y = [], x
for _ in range(25):
    q = int(y)
    a.append(q)
    y = 1 / (y - q)
print("partial quotients:", a)
h0, h1, k0, k1 = 0, 1, 1, 0
for q in a[:22]:
    h0, h1 = h1, q * h1 + h0
    k0, k1 = k1, q * k1 + k0
    L, A = h1, k1
    print("L = %d, A = %d, A|L ln2 - A ln3| = %.4f" % (L, A, abs(L * D(2).ln() - A * D(3).ln()) * A))
