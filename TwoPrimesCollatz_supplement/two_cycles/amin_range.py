"""Exact A_min for odd q in [QMIN, QMAX] by the loops of amin.py (windows q^A < 2^L <= (q+1)^A and (q-1)^A <= 2^L < q^A).
Output format of amin.py (header line, then 'q (A, L) | (A, L)').  Usage: python -I amin_range.py QMIN QMAX"""
import sys
def amin_T(q, AMAX):
    p = 1; p1 = 1
    for A in range(1, AMAX + 1):
        p *= q; p1 *= q + 1
        L = p.bit_length()            # least L with 2^L > q^A (q^A is not a power of 2)
        if (1 << L) <= p1:
            return A, L
    return None

def amin_U(q, AMAX):
    p = 1; p0 = 1
    for A in range(1, AMAX + 1):
        p *= q; p0 *= q - 1
        L = (p0 - 1).bit_length()     # least L with 2^L >= (q-1)^A
        if (1 << L) < p:
            return A, L
    return None


QMIN = int(sys.argv[1]); QMAX = int(sys.argv[2])
print("q  A_min(T_q) L  |  A_min(U_q) L")
for q in range(QMIN | 1, QMAX + 1, 2):
    print(q, amin_T(q, 10**6), "|", amin_U(q, 10**6))
