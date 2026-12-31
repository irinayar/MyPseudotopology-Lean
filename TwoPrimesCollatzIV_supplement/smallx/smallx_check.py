"""Check of the exact small-x law and of the rigorous bounds for P(A_min(q) <= x sqrt q), q odd in [2^n, 2^(n+1)).
For x < sqrt(ln2/2):  P -> 2*c*x^2/L = 6 x^2/(pi^2 ln 2)  (c=3/pi^2, L=ln 2).
For sqrt(L/2) <= x < sqrt(L):  c(x^2/L + L/(4x^2)) <= liminf <= limsup <= 2 c x^2/L.
Reads the data amin_n{n}.csv of ../2026-12-30_CollatzIVAminEmpirical/Computations (columns q,AT,AU).
usage: python -I smallx_check.py n [n ...]   (run from this folder)"""
import sys, csv, math
import numpy as np
L = math.log(2); c = 3 / math.pi ** 2
D = "../../2026-12-30_CollatzIVAminEmpirical/Computations/"
print("sqrt(L/2) = %.4f, sqrt(L) = %.4f" % (math.sqrt(L / 2), math.sqrt(L)))
data = {}
for n in [int(a) for a in sys.argv[1:]]:
    q, aT, aU = [], [], []
    for row in csv.DictReader(open(D + "amin_n%d.csv" % n)):
        q.append(int(row["q"])); aT.append(int(row["AT"])); aU.append(int(row["AU"]))
    data[n] = (np.array(q, float), np.array(aT), np.array(aU))
ns = sorted(data)
print("exact regime x < sqrt(L/2): observed A_min fraction minus 2 c x^2 / L")
print("x      2cx^2/L  " + "  ".join("n=%-2d diff " % n for n in ns))
worst = {n: 0.0 for n in ns}
for x in [0.1, 0.2, 0.3, 0.4, 0.5, 0.55, 0.58]:
    pred = 2 * c * x * x / L
    line = "%-5.2f  %.5f  " % (x, pred)
    for n in ns:
        q, aT, aU = data[n]; e = np.mean(np.minimum(aT, aU) <= x * np.sqrt(q))
        line += "%+.5f   " % (e - pred); worst[n] = max(worst[n], abs(e - pred))
    print(line)
print("largest |diff| in this table:  " + "  ".join("n=%d: %.5f" % (n, worst[n]) for n in ns))
print("single maps, x < sqrt(L): observed T and U fraction minus c x^2 / L, largest n")
n = ns[-1]; q, aT, aU = data[n]
for x in [0.2, 0.5, 0.7, 0.8, 0.83]:
    pred = c * x * x / L
    print("x=%.2f  c x^2/L=%.5f  T %+.5f  U %+.5f" % (x, pred, np.mean(aT <= x * np.sqrt(q)) - pred, np.mean(aU <= x * np.sqrt(q)) - pred))
print("bounds for sqrt(L/2) <= x < sqrt(L), largest n:  lower c(x^2/L+L/(4x^2)) <= observed <= upper 2 c x^2/L")
for x in [0.59, 0.62, 0.7, 0.8, 0.83]:
    lo = c * (x * x / L + L / (4 * x * x)); up = 2 * c * x * x / L
    e = np.mean(np.minimum(aT, aU) <= x * np.sqrt(q))
    print("x=%.4f  lower %.4f  observed %.4f  upper %.4f   inside: %s" % (x, lo, e, up, lo <= e <= up))
print("parity bias of the single maps at x=0.5: (T-U)/(T+U) for every n (0 iff floor(2^theta) odd and even are equally frequent among the counted fractions)")
for n in ns:
    q, aT, aU = data[n]; t = np.mean(aT <= 0.5 * np.sqrt(q)); u = np.mean(aU <= 0.5 * np.sqrt(q))
    print("n=%2d  T %.5f  U %.5f  (T-U)/(T+U) = %+.5f   count T %d  U %d" % (n, t, u, (t - u) / (t + u), np.sum(aT <= 0.5 * np.sqrt(q)), np.sum(aU <= 0.5 * np.sqrt(q))))
