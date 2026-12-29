"exact check of the possible entries of C for 29 classes; pair (i,j) and a third site k; from the counts for three sites and the row sums only"
from fractions import Fraction as F
import math
lo_eq=math.ceil(F(7,34)/F(4,85)); lo_ne=math.ceil(F(9,34)/F(4,85)); print('at least',lo_eq,'classes with three equal signs,',lo_ne,'for the other patterns')
for c in range(-29,30,2):                       # c=C_ij
    ks=[(a,b) for a in range(-29,30,2) for b in range(-29,30,2) if (29+c+a+b)%4==0 and (29+c+a+b)//4>=lo_eq and min(29+c-a-b,29-c+a-b,29-c-a+b)//4>=lo_ne]
    if not ks: continue
    s=[a+b for a,b in ks]; need=-2*(29+c)        # sum over the 16 other sites
    if 16*min(s)<=need<=16*max(s): print('C_ij =',c,' C_ik+C_jk in',sorted(set(s)),' C_ik-C_jk in',sorted({a-b for a,b in ks}))
    else: print('C_ij =',c,'impossible: 16 sums from',min(s),'to',max(s),'cannot give',need)
