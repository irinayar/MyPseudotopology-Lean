"""A_min^T(q), A_min^U(q) for odd q by floating-point logarithms with an exactness guard (cases within 1e-9 of an integer are decided with exact integers),
and the excess A_min - (ln 2 / 2) q.  Cross-checked against amin.py for q <= 20001 (by the caller).  Usage: python -I amin_float.py QMIN QMAX"""
import sys, math, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from amin import amin_T, amin_U
LN2 = math.log(2)
def aminT(q):
    lq, lq1 = math.log2(q), math.log2(q + 1)
    A = 1
    while True:
        x = A * lq; L = math.floor(x) + 1; y = A * lq1
        if abs(L - x) < 1e-9 or abs(y - L) < 1e-9 or abs(x - round(x)) < 1e-9:
            # exact decision for this A
            p = q ** A; p1 = (q + 1) ** A; Lx = p.bit_length()
            if (1 << Lx) <= p1: return A
        elif L <= y: return A
        A += 1
def aminU(q):
    lq, lq0 = math.log2(q), math.log2(q - 1)
    A = 1
    while True:
        x = A * lq0; y = A * lq; L = math.ceil(x)
        if abs(L - x) < 1e-9 or abs(y - L) < 1e-9:
            p0 = (q - 1) ** A; p = q ** A; Lx = (p0 - 1).bit_length()
            if (1 << Lx) < p: return A
        elif L < y: return A
        A += 1
if __name__ == "__main__":
    QMIN, QMAX = int(sys.argv[1]), int(sys.argv[2])
    c = LN2 / 2
    bestT = bestU = (-9, 0, 0)
    bad = 0
    for q in range(QMIN | 1, QMAX + 1, 2):
        aT, aU = aminT(q), aminU(q)
        if q <= 3000:
            if aT != amin_T(q, 10 ** 6)[0] or aU != amin_U(q, 10 ** 6)[0]: bad += 1; print("MISMATCH with exact", q)
        if aT - c * q > bestT[0]: bestT = (aT - c * q, q, aT)
        if aU - c * q > bestU[0]: bestU = (aU - c * q, q, aU)
    print("q in [%d, %d] odd: largest A_min^T - (ln2/2) q = %.4f at q = %d (A = %d); largest A_min^U - (ln2/2) q = %.4f at q = %d (A = %d); mismatches with exact: %d" % (QMIN, QMAX, bestT[0], bestT[1], bestT[2], bestU[0], bestU[1], bestU[2], bad))
