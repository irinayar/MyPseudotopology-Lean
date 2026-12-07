"""The first 2000 partial quotients of log2 3 = ln3/ln2 (3200 digits; the same quotients come out with 2800 digits), the five largest of even
and of odd index, and A*delta = A (L ln2 - A ln3) at the convergents L/A just before the five largest even-index quotients (TwoPrimesVI, question
on 2^L - 3^A). Finite computation."""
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


N = 2000
a = pqs(3200, N)
assert a == pqs(2800, N)
getcontext().prec = 3200
L2, L3 = D(2).ln(), D(3).ln()
ev = sorted(((a[i], i) for i in range(2, N, 2)), reverse=True)[:5]
od = sorted(((a[i], i) for i in range(1, N, 2)), reverse=True)[:5]
print("five largest even-index partial quotients (value, index):", ev)
print("five largest odd-index partial quotients (value, index):", od)
want = {i - 1 for _, i in ev}
h0, h1, k0, k1 = 0, 1, 1, 0
for i, q in enumerate(a[:N - 1]):
    h0, h1 = h1, q * h1 + h0
    k0, k1 = k1, q * k1 + k0
    if i in want:
        d = h1 * L2 - k1 * L3
        print("convergent index %d: next quotient a_%d = %d, A has %d digits, side %s, A*delta = %.6e"
              % (i, i + 1, a[i + 1], len(str(k1)), "above" if d > 0 else "below", k1 * d))
