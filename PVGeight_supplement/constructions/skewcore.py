"""Conference cores from skew Hadamard matrices, and the resulting boundary laws (exact checks).
Skew Hadamard matrix of order h: S = I + K, K^T = -K, S S^T = h I.  Doubling: [[I+K, I+K], [K-I, I-K]].
Signs D K D make the first row of K equal to (0,1,...,1); deleting first row and column leaves a core of order h-1."""
from fractions import Fraction as F
import numpy as np
from doubling_core import hadamard, check, lower, double

def skew_paley(p):
    chi = [0] + [1 if pow(x, (p-1)//2, p) == 1 else -1 for x in range(1, p)]; K = np.zeros((p+1, p+1), dtype=int)
    K[0, 1:] = 1; K[1:, 0] = -1; K[1:, 1:] = [[chi[(i-j) % p] for j in range(p)] for i in range(p)]; return K
def skew(h):
    if h - 1 in (3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83): K = skew_paley(h - 1)
    else:
        L = skew(h//2); I = np.eye(h//2, dtype=int); K = np.block([[L, I+L], [L-I, -L]])
    assert (K.T == -K).all() and (K @ K.T == (h-1)*np.eye(h, dtype=int)).all(); return K
def core(m):
    K = skew(m+1); d = K[0].copy(); d[0] = 1; K = d[:, None]*K*d; C = K[1:, 1:]
    assert (np.abs(C).sum(0) == m-1).all() and not np.diag(C).any() and not C.sum(0).any() and not C.sum(1).any() and (C.T @ C == m*np.eye(m, dtype=int) - 1).all(); return C
def odd(m):
    C = core(m); N = 4*(m//4+1); H = hadamard(N); H = H*H[:, [0]]; U = H[:, 1:m+1]; law = [(tuple(u)+tuple(-u), F(m-1, (2*m-1)*N)) for u in U]
    for j in range(m):
        for e in (1, -1):
            a = C[j].copy(); b = C[j].copy(); a[j] = e; b[j] = -e; law.append((tuple(a)+tuple(b), F(1, 2*(2*m-1))))
    return law, N
print("sites  rows  2(n-1)  lower bound")
for m in (15, 39, 63):
    law, N = odd(m); n = 2*m; check(law, n); print(f"{n:5d} {len(law):5d} {2*(n-1):7d} {lower(n):8d}      core of order {m}: {N} + {n}")
    if n <= 62: law2 = double(law, n, 4*(n//4+1)); check(law2, 2*n); print(f"{2*n:5d} {len(law2):5d} {2*(2*n-1):7d} {lower(2*n):8d}      doubled: {len(law)} + {4*(n//4+1)}")
