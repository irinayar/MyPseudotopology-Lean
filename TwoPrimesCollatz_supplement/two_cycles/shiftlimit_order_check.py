# Check: order of the subgroup {(k*P_i/g' mod 1)_{i>=3}} equals g'/gcd(g',P_3..P_s).
import random
from math import gcd
from functools import reduce
from fractions import Fraction
random.seed(7)
bad=0; n=0
for _ in range(3000):
    d=random.choice([1,2,3])
    g=random.randint(2,400)
    Ps=[random.randint(1,5000) for _ in range(d)]
    pts={tuple(Fraction(k*p,g)%1 for p in Ps) for k in range(g)}
    N=g//reduce(gcd,Ps+[g])
    n+=1
    if len(pts)!=N: bad+=1
print("cases",n,"mismatches",bad)
