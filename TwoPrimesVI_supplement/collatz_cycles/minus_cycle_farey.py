"""3x-1 map: all possible (L, A) of a further cycle whose elements all exceed M0: L/A in (y, x), y = log2(3 - 1/M0), x = log2 3.
Stern-Brocot neighbours p/q < y < x < r/s whose mediant is the first fraction in the interval (rq - ps = 1); every (L, A) between them is
(ap + br, aq + bs), a = rA - sL >= 1, b = qL - pA >= 1, with alpha < a/b < beta. Exact, 200 digits; necessary condition only."""
from decimal import Decimal as D, getcontext

getcontext().prec = 200
LN2 = D(2).ln()
x = D(3).ln() / LN2
for e in (40, 68):
    y = (D(3) - 1 / D(2) ** e).ln() / LN2
    p, q, r, s = 1, 1, 2, 1
    while True:
        mp, mq = p + r, q + s
        v = D(mp) / D(mq)
        if v <= y:
            p, q = mp, mq
        elif v >= x:
            r, s = mp, mq
        else:
            break
    assert r * q - p * s == 1
    alpha = (D(r) - x * D(s)) / (x * D(q) - D(p))
    beta = (D(r) - y * D(s)) / (y * D(q) - D(p))
    print("M0 = 2^%d: L = %d a + %d b, A = %d a + %d b, a, b >= 1, %.10f < a/b < %.6f; least (a = b = 1): L = %d, A = %d"
          % (e, p, r, q, s, alpha, beta, p + r, q + s))
