import numpy as np, math, sys
SC = r"C:/Users/Irina/AppData/Local/Temp/claude/s/895354821269/scratchpad/"
J = np.load(SC + "J6e7.npy", mmap_mode="r")
N = len(J) - 2
print("N =", N)
D = np.arange(len(J), dtype=np.int64)
Jv = np.asarray(J, dtype=np.int64)
sqD = np.sqrt(D.astype(np.float64))
# R07: nonpositive deviations
lo = 5
mask = np.zeros(len(J), bool)
mask[lo:N+1] = Jv[lo:N+1] <= sqD[lo:N+1] + 1e-9
bad = D[mask]
isq1 = [d for d in bad if int(math.isqrt(d-1))**2 == d-1 and math.isqrt(d-1) >= 2]
print("R07: nonpositive count", len(bad), " of the form n^2+1:", len(isq1), " first", bad[:5].tolist())
nmax = math.isqrt(N-1)
exp = [n*n+1 for n in range(3, nmax+1) if n*n+1 >= 5]
print("R07: all D<=N of form n^2+1, n>=3 are nonpositive:", all(mask[e] for e in exp), " J=n there:", all(Jv[e]==math.isqrt(e-1) for e in exp))
print("R07: nonpositive at square D:", any(mask[n*n] for n in range(3, math.isqrt(N)+1)))
print("R07: exact zero deviations (J == sqrt D):", int(np.sum(np.abs(Jv[5:N+1]-sqD[5:N+1]) < 1e-9)))
for X in (4_000_000, 6_000_000//1):
    print("R07/R08: nonpositive up to", X, int(np.sum(mask[5:X+1])))
# R10: J(D+1) <= J(D)+1
inc = Jv[6:N+1] - Jv[5:N]
print("R10: max J(D+1)-J(D) =", int(inc.max()), " min", int(inc.min()))
# R06
for X in (10**6, 4*10**6, 10**7, 3*10**7, 6*10**7):
    c = int(np.sum(Jv[5:X+1] <= sqD[5:X+1] + 1 + 1e-9))
    print("R06: X=%d count=%d  (4/3)X^(3/4)=%.0f ratio=%.4f" % (X, c, 4/3*X**0.75, c/(4/3*X**0.75)))
# R08 thresholds on upper half intervals (E/2, E]
Z = (Jv[5:N+1] - sqD[5:N+1]) / (D[5:N+1].astype(np.float64)) ** (1/6)
Dz = D[5:N+1]
for E in (250000, 1000000, 4000000):
    sel = (Dz > E//2) & (Dz <= E)
    z = Z[sel]
    print("R08: E=%d  Z<=0.5: %d  Z<=1: %d  n=%d mean=%.5f max=%.5f at %d" % (E, (z<=0.5).sum(), (z<=1).sum(), z.size, z.mean(), z.max(), Dz[sel][z.argmax()]))
# R09: window count of D with J(D)=j
def A(t):
    return 0 if t < 0 else 1 + int((math.isqrt(1+4*t) - 1)//2)
def pronic(m):
    k = math.isqrt(m); return k*(k+1) == m
badj = []
for j in range(5, math.isqrt(N)):
    a, b = (j-1)**2 + 2, j*j + 1
    seg = Jv[a:b+1]
    cnt = int(np.sum(seg == j))
    # distinct values of D - something? also distinct count of J values
    I = 1 if (pronic(j-2) or pronic(j-4)) else 0
    f = A(j-2) + A(j-4) + 1 - I
    if cnt != f:
        badj.append((j, cnt, f))
print("R09: j in [5, %d): mismatches between #{D in window: J=j} and the formula: %d; first %s" % (math.isqrt(N), len(badj), badj[:6]))
