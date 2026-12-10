"""Independent check of Lemma lem:a2 without using it: for every odd q, 3 <= q <= QMAX, and both maps,
find ALL cycles with A = 2 odd elements, n1 != n2, by the Bohm-Sontacchi equation
   n1 * (2^L - q^2) = q + 2^a   (T_q)   or   n1 * (q^2 - 2^L) = q + 2^a   (U_q),
over ALL L with 2^L within the exact windows q^2 < 2^L <= (q+1)^2 (T_q), (q-1)^2 <= 2^L < q^2 (U_q)
and ALL a in 1..L-1 (no restriction a < b, no restriction on L parity).  Each candidate is verified by running the map.
Usage: python -I a2_bruteforce.py QMAX
"""
import sys


def T(q, n):
    x = q * n + 1
    return x >> ((x & -x).bit_length() - 1)


def U(q, n):
    x = q * n - 1
    return x >> ((x & -x).bit_length() - 1)


qmax = int(sys.argv[1])
found = {"T": [], "U": []}
nL = 0
for q in range(3, qmax + 1, 2):
    # T_q: q^2 < 2^L <= (q+1)^2
    for L in range(1, 2 * (q + 1).bit_length() + 2):
        N = 1 << L
        if q * q < N <= (q + 1) ** 2:
            d = N - q * q
            nL += 1
            for a in range(1, L):
                m = q + (1 << a)
                if m % d == 0:
                    n1 = m // d
                    n2 = (q + (1 << (L - a))) // d
                    if n1 % 2 == 1 and n2 % 2 == 1 and n1 != n2 and T(q, n1) == n2 and T(q, n2) == n1:
                        found["T"].append((q, L, a, n1, n2))
        # U_q: (q-1)^2 <= 2^L < q^2
        if (q - 1) ** 2 <= N < q * q:
            d = q * q - N
            nL += 1
            for a in range(1, L):
                m = q + (1 << a)
                if m % d == 0:
                    n1 = m // d
                    n2 = (q + (1 << (L - a))) // d
                    if n1 % 2 == 1 and n2 % 2 == 1 and n1 != n2 and U(q, n1) == n2 and U(q, n2) == n1:
                        found["U"].append((q, L, a, n1, n2))
print("QMAX", qmax, "(q,L,map) windows examined:", nL)
for k in "TU":
    print(k, "cycles with A=2 (q, L, a, n1, n2), each cycle twice (a and L-a):")
    for f in found[k]:
        print("  ", f)
