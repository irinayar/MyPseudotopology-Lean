"""The first 2000 partial quotients of log2 3 = ln3/ln2 (3200 digits; the same quotients come out with 2800 digits), the largest of even and of
odd index, and A*delta = A (L ln2 - A ln3) at the convergents L/A just before the three largest even-index quotients (TwoPrimesVI, question on
2^L - 3^A). Finite computation."""
from decimal import Decimal as D, getcontext


def pqs(prec, n):
    getcontext().prec = prec
    x = D(3).ln() / D(2).ln()
    a, y = [], x
    for _ in range(n):
        q = int(y)
        a.append(q)
        y = 1 / (y - q)
    return a


a = pqs(3200, 2000)
assert a == pqs(2800, 2000)
getcontext().prec = 3200
L2, L3 = D(2).ln(), D(3).ln()
ev = sorted((a[i], i) for i in range(2, 2000, 2))[-5:]
od = sorted((a[i], i) for i in range(1, 2000, 2))[-5:]
print("largest even-index partial quotients (value, index):", ev)
print("largest odd-index partial quotients (value, index):", od)
h0, h1, k0, k1 = 0, 1, 1, 0
for i, q in enumerate(a[:600]):
    h0, h1 = h1, q * h1 + h0
    k0, k1 = k1, q * k1 + k0
    if a[i + 1] in (964, 2436, 3308) and (i + 1) % 2 == 0:
        d = h1 * L2 - k1 * L3
        print("convergent index %d: next quotient %d, A has %d digits, side %s, A*delta = %.4e"
              % (i, a[i + 1], len(str(k1)), "above" if d > 0 else "below", k1 * d))
