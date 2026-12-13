# parity_split_check.py: odd q only, T and U separately, Q=2^15, x=0.9 (claim 5656 / 5978, 2.99 sd)
import math, sys
sys.path.insert(0, '.')
src = open('lowertail_recheck.py').read().split('xs = [')[0]
exec(src)
Q = 2 ** 15; x = 0.9
oT = oU = 0
for q in range(Q + 1, 2 * Q, 2):
    bd = x * math.sqrt(q); sm = int(0.9 * math.sqrt(q)) + 1
    a = least_den(q, 'T', sm); b = least_den(q, 'U', sm)
    oT += a is not None and a <= bd; oU += b is not None and b <= bd
n = oT + oU
print(f"odd q, Q=2^15, x=0.9: T {oT}, U {oU}, sum {n}, deviation {(oU-oT)/2}, in binomial sd: {abs(oT-n/2)/(math.sqrt(n)/2):.2f}")
