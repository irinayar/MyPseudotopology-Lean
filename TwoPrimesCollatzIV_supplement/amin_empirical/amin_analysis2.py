import sys, csv, math, numpy as np
M = 6000
u = (np.arange(M) + 0.5) / M
U, V = np.meshgrid(u, u, indexing="ij"); mask = (U + V) > 1; W = 1.0 / (U * V)
def F(t): return 6 / math.pi ** 2 * float(np.sum(np.minimum(t, W)[mask])) / M ** 2
LN2 = math.log(2)
ns = [int(a) for a in sys.argv[1:]]
D = {}
for n in ns:
    q, aT, aU = [], [], []
    for row in csv.DictReader(open("amin_n%d.csv" % n)):
        q.append(int(row["q"])); aT.append(int(row["AT"])); aU.append(int(row["AU"]))
    D[n] = (np.array(q, float), np.array(aT), np.array(aU))
print("model: single map F(x^2/ln2), min of both maps F(2x^2/ln2)")
for x in [0.5, 0.6, 0.7, 0.85, 1.0, 1.5, 2.0]:
    t = x * x / LN2
    print("x=%.2f  F(t)=%.4f  F(2t)=%.4f" % (x, F(t), F(2 * t)))
    for n in ns:
        q, aT, aU = D[n]; s = x * np.sqrt(q)
        print("    n=%2d  T %.4f  U %.4f  (T+U)/2-F(t) %+.4f   min %.4f  min-F(2t) %+.4f" % (n, np.mean(aT <= s), np.mean(aU <= s), (np.mean(aT <= s) + np.mean(aU <= s)) / 2 - F(t), np.mean(np.minimum(aT, aU) <= s), np.mean(np.minimum(aT, aU) <= s) - F(2 * t)))
