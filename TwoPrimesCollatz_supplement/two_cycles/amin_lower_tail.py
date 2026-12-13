"""Lower tail of A_min/sqrt(q): for 0 < x < sqrt(ln 2) the number of integers q in [Q, 2Q) with A_min(q) <= x sqrt(q) is (3 x^2 / (pi^2 ln 2)) Q + O(sqrt(Q) log Q)
(a theorem of the draft: a fraction p/s with 2^(p/s) in [Q, 2Q) lies in the window of q = floor(2^(p/s)) (T) resp. q = floor(2^(p/s)) + 1 (U), and no two
fractions of denominators <= x sqrt(q) share a window).  This program counts exactly, for all integers q in [Q, 2Q) (and separately the odd q), with the
loops of amin.py cut at A <= x sqrt(q), and compares with the formula.  Usage: python -I amin_lower_tail.py LOGQ_MIN LOGQ_MAX X [X ...]"""
import sys, math
def amin_T_le(q, N):
    p = 1; p1 = 1
    for A in range(1, N + 1):
        p *= q; p1 *= q + 1
        if (1 << p.bit_length()) <= p1: return True
    return False
def amin_U_le(q, N):
    p = 1; p0 = 1
    for A in range(1, N + 1):
        p *= q; p0 *= q - 1
        if (1 << (p0 - 1).bit_length()) < p: return True
    return False
a, b = int(sys.argv[1]), int(sys.argv[2]); xs = [float(v) for v in sys.argv[3:]]
print("x = 0.4784 (10%%), 0.7550 (25%%), 0.8 ... ; sqrt(ln 2) = %.4f; formula c(x) = 3 x^2 / (pi^2 ln 2) = %.5f x^2" % (math.sqrt(math.log(2)), 3 / (math.pi ** 2 * math.log(2))))
for k in range(a, b + 1):
    Q = 1 << k
    for x in xs:
        c = 3 * x * x / (math.pi ** 2 * math.log(2))
        out = []
        for kind, f in (("T", amin_T_le), ("U", amin_U_le)):
            allq = 0; oddq = 0
            for q in range(Q, 2 * Q):
                if f(q, int(x * math.sqrt(q))):
                    allq += 1
                    if q & 1: oddq += 1
            out.append("%s: all %d (pred %.1f, diff %+.1f)  odd %d (pred %.1f, diff %+.1f)" % (kind, allq, c * Q, allq - c * Q, oddq, c * Q / 2, oddq - c * Q / 2))
        print("Q = 2^%d  x = %.4f  " % (k, x) + "   ".join(out))
