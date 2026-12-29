"""Boundary laws on n = 2m sites, m odd (pair correlations -1/(n-1), fair bits); exact checks.
Sites are pairs (i,i'), i = 1..m.  C is a conference core of order m: zero diagonal, +-1 elsewhere,
C C^T = m I - J, zero row and column sums.  H is a Hadamard matrix of order N >= m+1.
  mass (m-1)/(2m-1): rows (u,-u), u = m nonconstant columns of H, N equal weights;
  mass m/(2m-1):     for each j and each sign e: pair j is (e,-e), every other pair i is (C_ji, C_ji); 2m equal weights.
Total N + 2m rows."""
import itertools
from fractions import Fraction as F
import numpy as np
from doubling_core import hadamard, check, lower, double

def field(q):
    if q == 9:                                                  # GF(9) = GF(3)[i], i^2 = -1
        E = list(itertools.product(range(3), repeat=2)); sub = lambda a, b: ((a[0]-b[0]) % 3, (a[1]-b[1]) % 3)
        mul = lambda a, b: ((a[0]*b[0]-a[1]*b[1]) % 3, (a[0]*b[1]+a[1]*b[0]) % 3); zero = (0, 0)
    elif q == 25:                                               # GF(5)[t], t^2 = 2
        E = list(itertools.product(range(5), repeat=2)); sub = lambda a, b: ((a[0]-b[0]) % 5, (a[1]-b[1]) % 5)
        mul = lambda a, b: ((a[0]*b[0]+2*a[1]*b[1]) % 5, (a[0]*b[1]+a[1]*b[0]) % 5); zero = (0, 0)
    elif q == 27:                                               # GF(3)[t], t^3 = t + 2
        E = list(itertools.product(range(3), repeat=3)); sub = lambda a, b: tuple((x-y) % 3 for x, y in zip(a, b)); zero = (0, 0, 0)
        def mul(a, b):
            c = [0]*5
            for i in range(3):
                for j in range(3): c[i+j] += a[i]*b[j]
            for d in (4, 3): c[d-2] += c[d]; c[d-3] += 2*c[d]; c[d] = 0
            return tuple(v % 3 for v in c[:3])
    else: E = list(range(q)); sub = lambda a, b: (a-b) % q; mul = lambda a, b: a*b % q; zero = 0
    Q = {mul(a, a) for a in E if a != zero}; assert len(Q) == (q-1)//2
    chi = lambda a: 0 if a == zero else 1 if a in Q else -1
    return np.array([[chi(sub(a, b)) for b in E] for a in E])

def odd(m):
    C = field(m); I = np.eye(m, dtype=int); assert (C @ C.T == m*I - 1).all() and not C.sum(0).any() and not C.sum(1).any()
    N = 4*((m+1+3)//4); H = hadamard(N); H = H * H[:, [0]]; U = H[:, 1:m+1]; law = []
    for u in U: law.append((tuple(u) + tuple(-u), F(m-1, (2*m-1)*N)))
    for j in range(m):
        for e in (1, -1):
            a = C[j].copy(); b = C[j].copy(); a[j] = e; b[j] = -e; law.append((tuple(a) + tuple(b), F(1, 2*(2*m-1))))
    return law, N
if __name__ == "__main__":
    print("sites  rows  2(n-1)  lower bound"); laws = {}
    for m in (3, 5, 7, 9, 11, 13, 17, 19, 23, 25, 27, 29, 31):
        law, N = odd(m); n = 2*m; check(law, n); laws[n] = law; print(f"{n:5d} {len(law):5d} {2*(n-1):7d} {lower(n):8d}      {N} + {2*m}")
    print("then doubled:")
    for m in (14, 18, 22, 26):
        N = 4*(m//4+1); law = double(laws[m], m, N); check(law, 2*m); print(f"{2*m:5d} {len(law):5d} {2*(2*m-1):7d} {lower(2*m):8d}      {len(laws[m])} + {N}")
