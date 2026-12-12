"""Check of Proposition (the multipliers 2^m +- 1): A_min^T(2^m + 1) = ceil(ln 2 / ln(1 + 2^(1-m))) (m >= 2) and
A_min^U(2^m - 1) = ceil(ln 2 / (-ln(1 - 2^(1-m)))) (m >= 3), against the exact windows of amin.py.  Usage: python -I amin_2m_check.py MMAX"""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from amin import amin_T, amin_U
MMAX = int(sys.argv[1])
ok = True
print("m  q=2^m+1  A_min^T  formula | q=2^m-1  A_min^U  formula")
for m in range(2, MMAX + 1):
    qT, qU = 2 ** m + 1, 2 ** m - 1
    aT = amin_T(qT, 10 ** 7)[0]; fT = math.ceil(math.log(2) / math.log(1 + 2.0 ** (1 - m)))
    aU = amin_U(qU, 10 ** 7)[0]; fU = math.ceil(math.log(2) / (-math.log(1 - 2.0 ** (1 - m))))
    print(m, qT, aT, fT, "|", qU, aU, fU, "" if (aT == fT and aU == fU) else "  <-- DIFFERENT")
    ok &= (aT == fT) and (aU == fU)
print("all equal for m = 2..%d" % MMAX if ok else "MISMATCH")
