import sys, csv, math, numpy as np
M = 6000
u = (np.arange(M) + 0.5) / M
U, V = np.meshgrid(u, u, indexing="ij")
mask = (U + V) > 1
W = 1.0 / (U * V)
def F(t):          # F(t) = 1 - G_inf(t) = (6/pi^2) * iint_D min(t, 1/(uv))
    return 6 / math.pi ** 2 * float(np.sum(np.minimum(t, W)[mask])) / M ** 2
LN2 = math.log(2); c = 3 / math.pi ** 2
ns = [int(a) for a in sys.argv[1:]]
data = {}
for n in ns:
    q, aT, aU = [], [], []
    for row in csv.DictReader(open("amin_n%d.csv" % n)):
        q.append(int(row["q"])); aT.append(int(row["AT"])); aU.append(int(row["AU"]))
    q = np.array(q, dtype=float); data[n] = (q, np.array(aT), np.array(aU))
print("c=3/pi^2=%.5f, 5c/4=%.5f, F(1)=%.5f (x=sqrt(ln2)=%.4f)" % (c, 5 * c / 4, F(1.0), math.sqrt(LN2)))
xs = [0.83, 0.85, 0.90, 1.0, 1.2, 1.5, 2.0, 3.0]
print("%-5s %-7s " % ("x", "t") + "  ".join("n=%-3d" % n for n in ns) + "   F(t)   F(3t)   [F(t)<=lim<=F(3t) sandwich]")
for x in xs:
    t = x * x / LN2
    emp = []
    for n in ns:
        q, aT, aU = data[n]; am = np.minimum(aT, aU)
        emp.append(float(np.mean(am <= x * np.sqrt(q))))
    print("%-5.2f %-7.4f " % (x, t) + "  ".join("%.4f" % e for e in emp) + "   %.4f  %.4f" % (F(t), F(3 * t)))
print("single maps, fraction with A^T <= x sqrt q  /  A^U <= x sqrt q  (largest n)")
n = ns[-1]; q, aT, aU = data[n]
for x in xs: print("x=%.2f  T: %.4f  U: %.4f  min: %.4f  both: %.4f" % (x, np.mean(aT <= x * np.sqrt(q)), np.mean(aU <= x * np.sqrt(q)), np.mean(np.minimum(aT, aU) <= x * np.sqrt(q)), np.mean(np.maximum(aT, aU) <= x * np.sqrt(q))))
