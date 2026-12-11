"""Smallest number A of odd elements which a cycle of T_q (resp. U_q) can have, for odd q, from the exact windows
  T_q: q^A < 2^L <= (q+1)^A   (a cycle with A odd elements and L halvings, A >= 1),
  U_q: (q-1)^A <= 2^L < q^A.
A_min(q) = the least A >= 1 for which an integer L exists.  (Necessary condition only: it does not say that a cycle exists.)
Usage: python -I amin.py QMAX [AMAX]"""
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

if __name__ == "__main__":
    QMAX = int(sys.argv[1]); AMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    print("q  A_min(T_q) L  |  A_min(U_q) L")
    for q in range(3, QMAX + 1, 2):
        a = amin_T(q, AMAX); b = amin_U(q, AMAX) if q > 1 else None
        print(q, a if a else "> %d" % AMAX, "|", b if b else "> %d" % AMAX)
