"""All cycles with A = 2 odd elements of T_q(n)=(qn+1)/2^v and U_q(n)=(qn-1)/2^v,
for EVERY odd q whose square is within reach of 2^L, L <= L0.

Reduction (proved in TwoPrimesVII, Lemma lem:a2):
  a cycle (n1,n2), n1 != n2, with halvings a < b (a+b=L) of T_q:
      d := 2^L - q^2 > 0,  d*n1 = q + 2^a,  d*n2 = q + 2^b,
      L odd and q = isqrt(2^L)                      (q must be odd).
  For U_q:  d := q^2 - 2^L > 0, d*n1 = q + 2^a, d*n2 = q + 2^b,
      L odd and q = isqrt(2^L) + 1                  (q must be odd).
So for each odd L there is at most one q per map; test the divisibility d | q + 2^a, a < L/2.
Usage: python -I a2_search.py L0
"""
import sys
from math import isqrt


def T(q, n):
    x = q * n + 1
    v = (x & -x).bit_length() - 1
    return x >> v


def U(q, n):
    x = q * n - 1
    v = (x & -x).bit_length() - 1
    return x >> v


def scan(L0):
    hitsT, hitsU = [], []
    nq = [0, 0]
    for L in range(3, L0 + 1, 2):
        k = (L - 1) // 2
        N = 1 << L
        s = isqrt(N)
        # T_q
        q = s
        if q % 2 == 1 and q >= 3:
            nq[0] += 1
            d = N - q * q
            for a in range(1, k + 1):
                m = q + (1 << a)
                if m % d == 0:
                    b = L - a
                    n1 = m // d
                    n2 = (q + (1 << b)) // d
                    assert T(q, n1) == n2 and T(q, n2) == n1 and n1 != n2
                    hitsT.append((q if q.bit_length() < 60 else None, L, a, b, d, n1 if n1.bit_length() < 80 else None, n2 if n2.bit_length() < 80 else None, q.bit_length()))
        # U_q
        q = s + 1
        if q % 2 == 1 and q >= 3 and q * q > N:
            nq[1] += 1
            d = q * q - N
            for a in range(1, k + 1):
                m = q + (1 << a)
                if m % d == 0:
                    b = L - a
                    n1 = m // d
                    n2 = (q + (1 << b)) // d
                    assert U(q, n1) == n2 and U(q, n2) == n1 and n1 != n2
                    hitsU.append((q if q.bit_length() < 60 else None, L, a, b, d, n1 if n1.bit_length() < 80 else None, n2 if n2.bit_length() < 80 else None, q.bit_length()))
    return hitsT, hitsU, nq


if __name__ == "__main__":
    L0 = int(sys.argv[1])
    hT, hU, nq = scan(L0)
    print("L0 =", L0, " odd L candidates with odd q: T:", nq[0], " U:", nq[1])
    print("T_q cycles with A=2 (q, L, a, b, d, n1, n2, bits(q)):")
    for h in hT:
        print("  ", h)
    print("U_q cycles with A=2:")
    for h in hU:
        print("  ", h)
