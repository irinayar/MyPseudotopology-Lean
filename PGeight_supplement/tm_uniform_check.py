# Check |sum_{a<=m<a+N} sigma(m) e(m beta)| <= 4 N^g/(1-2^-g), g = log2(16/(3 sqrt3))/2,
# for all a < 4096, 1 <= N <= 4096, beta on a grid of 257 points plus 64 random points (seed 1).
import numpy as np, math
g = math.log2(16/(3*math.sqrt(3)))/2
B = 4/(1-2**-g)
L = 8192
sig = np.array([(-1)**bin(m).count('1') for m in range(L)], dtype=float)
rng = np.random.default_rng(1)
betas = np.concatenate([np.linspace(0, 0.5, 257), rng.random(64)])
Ns = np.arange(1, 4097)
worst = 0.0; worst_at = None
for b in betas:
    P = np.concatenate([[0], np.cumsum(sig*np.exp(2j*np.pi*b*np.arange(L)))])
    for a in range(0, 4096, 1):
        v = np.abs(P[a+Ns]-P[a]) / Ns**g
        i = int(np.argmax(v))
        if v[i] > worst: worst, worst_at = float(v[i]), (float(b), a, int(Ns[i]))
print("gamma =", g, " bound constant 4/(1-2^-gamma) =", B)
print("max |S|/N^gamma =", worst, "at (beta, a, N) =", worst_at)
print("PASS" if worst <= B else "FAIL")
