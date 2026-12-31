"""sup-distance between the empirical distribution of A_min/sqrt(q) (and of the single-map A^T/sqrt q, A^U/sqrt q)
and the random-interval law F(t) = (6/pi^2) iint_{0<u,v<=1, u+v>1} min(t, 1/(uv)) du dv  at t = lambda x^2/ln2,
lambda = 1 (single map) or 2 (both maps)."""
import sys, csv, math, numpy as np
M = 4000
u = (np.arange(M) + 0.5) / M
U, V = np.meshgrid(u, u, indexing="ij"); mask = (U + V) > 1; W = (1.0 / (U * V))[mask]
def F(t): return 6 / math.pi ** 2 * float(np.sum(np.minimum(t, W))) / M ** 2
LN2 = math.log(2)
xs = np.linspace(0.05, 3.0, 119)
ts = xs ** 2 / LN2
Ft = np.array([F(t) for t in ts]); F2t = np.array([F(2 * t) for t in ts])
print("grid of %d x values in [0.05, 3.0]" % len(xs))
for n in [int(a) for a in sys.argv[1:]]:
    q, aT, aU = [], [], []
    for row in csv.DictReader(open("amin_n%d.csv" % n)):
        q.append(int(row["q"])); aT.append(int(row["AT"])); aU.append(int(row["AU"]))
    q = np.array(q, float); aT = np.array(aT); aU = np.array(aU); r = np.sqrt(q)
    emp = lambda a: np.array([np.mean(a / r <= x) for x in xs])
    eT, eU, eM = emp(aT), emp(aU), emp(np.minimum(aT, aU))
    print("n=%2d (%6d odd q): sup|T-F(t)|=%.4f  sup|U-F(t)|=%.4f  sup|min-F(2t)|=%.4f   [wrong normalisation: sup|min-F(t)|=%.4f]  1/sqrt(N)=%.4f" % (n, len(q), np.max(abs(eT - Ft)), np.max(abs(eU - Ft)), np.max(abs(eM - F2t)), np.max(abs(eM - Ft)), 1 / math.sqrt(len(q))))
