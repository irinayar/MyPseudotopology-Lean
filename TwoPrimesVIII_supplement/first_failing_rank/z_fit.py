import sys
import numpy as np
from math import gamma
J = np.load(sys.argv[1]).astype(np.float64)
N = len(J) - 2
B = 2 * 2 ** 0.5 / 3
cstar = B ** (-2 / 3)
print("Weibull(3/2) limit: P(Z>c)=exp(-B c^1.5); mean = Gamma(5/3)*c_* = %.5f" % (gamma(5 / 3) * cstar))
rows = []
k = 14
while 2 ** (k + 1) <= N:
    lo, hi = 2 ** k, 2 ** (k + 1)
    D = np.arange(lo + 1, hi + 1, dtype=np.float64)
    Z = (J[lo + 1:hi + 1] - np.sqrt(D)) / D ** (1 / 6)
    Dm = np.sqrt(lo * hi)
    p1 = float((Z <= 1).mean())
    a1 = ((-np.log(1 - p1)) / B) ** (2 / 3) - 1
    rows.append((Dm, Z.mean(), a1, p1))
    print("D~%.3g  mean %.4f  a(c=1) %.4f  a*D^(1/6) %.3f  mean+... " % (Dm, Z.mean(), a1, a1 * Dm ** (1 / 6)))
    k += 1
x = np.array([r[0] ** (-1 / 6) for r in rows]); y = np.array([r[1] for r in rows])
A = np.vstack([np.ones_like(x), x]).T
coef, *_ = np.linalg.lstsq(A, y, rcond=None)
print("fit mean = m0 + m1*D^(-1/6): m0=%.4f m1=%.3f ; residual max %.4f" % (coef[0], coef[1], np.abs(A @ coef - y).max()))
x2 = x[-6:]; y2 = y[-6:]
A2 = np.vstack([np.ones_like(x2), x2]).T
c2, *_ = np.linalg.lstsq(A2, y2, rcond=None)
print("last six windows only: m0=%.4f m1=%.3f" % (c2[0], c2[1]))
