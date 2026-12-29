"""Doubling construction for boundary laws (all pair correlations -1/(n-1), fair bits), exact checks.
From a boundary law on m sites (m even) with s rows and a Hadamard matrix of order N >= m+1:
  rows (u,-u), u = m columns (not the constant one) of the Hadamard matrix, total mass m/(2m-1), equal weights;
  rows (v, v), v from the law on m sites, total mass (m-1)/(2m-1).
Result: a boundary law on 2m sites with s + N rows."""
import itertools
from fractions import Fraction as F
import numpy as np

def paley1(p):
    chi = [0] + [1 if pow(x, (p - 1) // 2, p) == 1 else -1 for x in range(1, p)]
    S = np.zeros((p + 1, p + 1), dtype=int); S[0, 1:] = 1; S[1:, 0] = -1
    S[1:, 1:] = [[chi[(i - j) % p] for j in range(p)] for i in range(p)]
    return S + np.eye(p + 1, dtype=int)
def paley2(q):
    chi = [0] + [1 if pow(x, (q - 1) // 2, q) == 1 else -1 for x in range(1, q)]
    C = np.zeros((q + 1, q + 1), dtype=int); C[0, 1:] = C[1:, 0] = 1
    C[1:, 1:] = [[chi[(i - j) % q] for j in range(q)] for i in range(q)]; I = np.eye(q + 1, dtype=int)
    return np.block([[C + I, C - I], [C - I, -C - I]])
def hadamard(N):
    if N in (1, 2): H = np.array([[1]]) if N == 1 else np.array([[1, 1], [1, -1]])
    elif N - 1 in (3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131): H = paley1(N - 1)
    elif N // 2 - 1 in (5, 13, 17, 29, 37, 41, 53, 61): H = paley2(N // 2 - 1)
    else: K = hadamard(N // 2); H = np.block([[K, K], [K, -K]])
    assert (H @ H.T == N * np.eye(N, dtype=int)).all(); return H
def check(law, n):
    X = np.array([x for x, _ in law]); D = 1
    for _, p in law: D = np.lcm(D, p.denominator)
    w = np.array([int(p * int(D)) for _, p in law], dtype=object); X = X.astype(object)
    assert sum(w) == D and all(p > 0 for _, p in law) and len({tuple(x) for x, _ in law}) == len(law)
    assert not (X.sum(1) != 0).any() and not (X.T @ w != 0).any()
    G = X.T @ (w[:, None] * X); assert all(G[i, j] * (n - 1) == -D for i in range(n) for j in range(i))
def double(law, m, N):
    H = hadamard(N); H = H * H[:, [0]]; U = H[:, 1:m + 1]; assert N >= m + 1
    return [(tuple(u) + tuple(-u), F(m, (2 * m - 1) * N)) for u in U] + [(tuple(v) + tuple(v), p * F(m - 1, 2 * m - 1)) for v, p in law]
def lower(n): P = F(n, (n - 1) * (n + 4)) if n % 4 == 0 else F(n - 2, (n - 1) * (n + 2)); return -(-P.denominator // P.numerator)

