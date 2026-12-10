import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from test22_fast import excluded22
from limits_kl import test
bad = n = 0
ts = [-300, -278, -222, -220, -214, -166, -142, -98, -74, 30, 52, 60, 68, 84, 90, 156, 182, 252, 276]
for M in [5, 7, 11, 13, 17, 19, 85, 73, 247, 365, 511, 949, 1897, 2981, 4369, 5299, 6481, 9841, 21845, 92411, 217613, 337573, 613273]:
    a = sorted(excluded22(M, ts)); b = sorted(test(M, ts, 2, 2)); n += 1
    if a != b:
        bad += 1; print("DISAGREE", M, a, b)
print("moduli", n, "disagreements", bad)
