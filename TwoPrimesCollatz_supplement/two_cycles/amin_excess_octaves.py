"""For each octave 2^m < q < 2^(m+1) (odd q): the largest A_min^T - (ln 2/2) q and A_min^U - (ln 2/2) q, with the q attaining it, using amin_float.py.
Usage: python -I amin_excess_octaves.py MMIN MMAX"""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from amin_float import aminT, aminU
c = math.log(2) / 2
for m in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    bT = (-9, 0, 0); bU = (-9, 0, 0)
    for q in range(2 ** m + 1, 2 ** (m + 1), 2):
        aT, aU = aminT(q), aminU(q)
        if aT - c * q > bT[0]: bT = (aT - c * q, q, aT)
        if aU - c * q > bU[0]: bU = (aU - c * q, q, aU)
    print("m=%d: T: %.4f at q=%d (A=%d) | U: %.4f at q=%d (A=%d)" % (m, bT[0], bT[1], bT[2], bU[0], bU[1], bU[2]), flush=True)
