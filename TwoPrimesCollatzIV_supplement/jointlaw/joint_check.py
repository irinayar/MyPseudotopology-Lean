"""Joint law of the two maps' small denominators (Collatz IV).
Part 1: for x <= sqrt(L/2) no odd q has both A^T(q) <= x sqrt q and A^U(q) <= x sqrt q (q large).
Part 2: for larger x compare the observed fraction with both small to 2F(t)-F(2t), t=x^2/L, F = 1 - G_infinity.
Part 3: common-centre Farey simulation (left and right window of lengths s/N^2, t/N^2 around a uniform centre):
        P(left), P(right), P(both) against F(s), F(t), F(s)+F(t)-F(s+t).
Reads ../../2026-12-30_CollatzIVAminEmpirical/Computations/amin_n{n}.csv (columns q,AT,AU).
usage: python -I joint_check.py n [n ...]"""
import sys, csv, math
import numpy as np
L = math.log(2); c = 3 / math.pi ** 2
D = "../../2026-12-30_CollatzIVAminEmpirical/Computations/"

def F(t, M=4000):
    """F(t) = (6/pi^2) * integral over D={0<b,d<=1, b+d>1} of min(t, 1/(b d)), midpoint rule on an M x M grid."""
    g = (np.arange(M) + 0.5) / M
    b = g[:, None]; d = g[None, :]
    mask = (b + d) > 1
    val = np.minimum(t, 1.0 / (b * d)) * mask
    return 6 / math.pi ** 2 * val.sum() / M ** 2

print("sqrt(L/2) = %.6f" % math.sqrt(L / 2))
print("sanity: F(0.5)=%.5f (c/2=%.5f)  F(1)=%.5f (c=%.5f)  F(2)=%.6f" % (F(.5), c / 2, F(1), c, F(2)))
data = {}
for n in [int(a) for a in sys.argv[1:]]:
    q, aT, aU = [], [], []
    for row in csv.DictReader(open(D + "amin_n%d.csv" % n)):
        q.append(int(row["q"])); aT.append(int(row["AT"])); aU.append(int(row["AU"]))
    data[n] = (np.array(q, float), np.array(aT), np.array(aU))
ns = sorted(data)
print("\nPart 1: number of odd q in the octave with BOTH A^T <= x sqrt q and A^U <= x sqrt q")
xs1 = [0.3, 0.4, 0.5, 0.55, 0.58, math.sqrt(L / 2)]
print("x        " + "  ".join("n=%-3d" % n for n in ns))
for x in xs1:
    print("%.5f  " % x + "  ".join("%-5d" % int(np.sum((data[n][1] <= x * np.sqrt(data[n][0])) & (data[n][2] <= x * np.sqrt(data[n][0])))) for n in ns))
print("largest q with both small, at x = sqrt(L/2) and at x = 0.5, by octave:")
for n in ns:
    q, aT, aU = data[n]
    for x in (math.sqrt(L / 2), 0.5):
        m = (aT <= x * np.sqrt(q)) & (aU <= x * np.sqrt(q))
        print("  n=%d x=%.4f  count %d  max q %s" % (n, x, m.sum(), int(q[m].max()) if m.any() else "-"))
n = ns[-1]; q, aT, aU = data[n]
print("\nPart 2: n=%d, observed both-small fraction against 2F(t)-F(2t), t = x^2/L" % n)
print("x      t       observed   2F(t)-F(2t)   diff      product F(t)^2")
for x in [0.55, 0.59, 0.62, 0.7, 0.8, 0.9, 1.0, 1.1, 1.2]:
    t = x * x / L
    e = np.mean((aT <= x * np.sqrt(q)) & (aU <= x * np.sqrt(q)))
    p = 2 * F(t) - F(2 * t)
    print("%.2f   %.4f  %.5f    %.5f      %+.5f   %.5f" % (x, t, e, p, e - p, F(t) ** 2))
print("\nPart 3: common-centre Farey simulation, N=300, 2,000,000 uniform centres")
N = 300
fr = sorted({a / b for b in range(1, N + 1) for a in range(0, b + 1)})
fr = np.array(fr)
rng = np.random.default_rng(20261231)
u = rng.random(2_000_000)
for (s, t) in [(0.5, 0.5), (0.3, 0.6), (1.0, 1.0), (1.5, 0.7)]:
    # left window (u - s/N^2, u], right window (u, u + t/N^2]
    iL = np.searchsorted(fr, u, side="right") - np.searchsorted(fr, u - s / N ** 2, side="right")
    iR = np.searchsorted(fr, u + t / N ** 2, side="right") - np.searchsorted(fr, u, side="right")
    hl = iL > 0; hr = iR > 0
    print("s=%.1f t=%.1f  P(left) %.5f (F(s)=%.5f)  P(right) %.5f (F(t)=%.5f)  P(both) %.5f (F(s)+F(t)-F(s+t)=%.5f)  cov %.5f (-c^2 s t = %.5f)" % (
        s, t, hl.mean(), F(s), hr.mean(), F(t), (hl & hr).mean(), F(s) + F(t) - F(s + t), (hl & hr).mean() - hl.mean() * hr.mean(), -c * c * s * t))
