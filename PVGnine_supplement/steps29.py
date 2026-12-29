"""Exact checks of the finite facts used for laws with 29 classes and a symmetry of order 3.  Masses in units of 1/170, fractions only."""
import itertools
from fractions import Fraction as F
from math import comb
DIR=[v for v in itertools.product((1,-1),repeat=6) if sum(v)==0 and v[5]==1]; assert len(DIR)==10
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
# different directions: products +-2, not divisible by 3
assert all(abs(dot(v,w))==2 for v in DIR for w in DIR if v!=w)
# all possible sum vectors: odd entries of size <=3 with sum 0; (t.v)^2 = 4 mod 32
T=[t for t in itertools.product((-3,-1,1,3),repeat=6) if sum(t)==0]; assert all(dot(t,v)**2%32==4 for t in T for v in DIR)
# second moment in a direction, and the consequences used
tot=170*(F(45,17)+F(9,17))*6; assert tot==3240
k=F(45,2); m=35-k; assert (tot-36*m)/k==124 and 288/k==F(64,5) and 32/F(64,5)==F(5,2) and 8*F(5,2)>m
assert (tot-36*35-4*135)/32==45 and F(288,32)==9                    # M_v = 45 - 9 f_v if no orbit is constant on a cycle
# number of moving orbits with a given odd site in the sixth triple
ok={-3,1,5,-5,-1,3}
one=[n for n in itertools.product(range(7),repeat=3) if sum(n)==6 and all(8+3+3*(2*x-6) in ok for x in n)]; zero=sorted({tuple(sorted(n)) for n in itertools.product(range(8),repeat=3) if sum(n)==7 and all(8+3*(2*x-7) in ok for x in n)})
print('sizes of the groups: one constant orbit',one,', no constant orbit',zero)
# trace of E for (7,8): 2c-10+17m
for c in (4,5,6): assert 7-F(17,18)*(18-F(8,3)*c*F(27,34))==2*c-10
assert 2*4-10+17*F(20,170)==0                                       # c=4, one constant orbit, m<=20/170
# signature count: n0+min(n+,n-)>=5 for the numbers h_p, +-h_1, +-h_2, +-h_3
for hp in (0,1):
    good=[z for z in range(4) if (hp==0)+2*z+min(3-z+(hp!=0),3-z)>=5]; print('h_p zero' if hp==0 else 'h_p not zero','-> possible numbers of zero pairs',good)
# two groups of two orbits with equal N: only masses 45/2, or the same two directions with the same masses
import random
random.seed(1); H=[F(a,7) for a in range(-150,151,10)]+[F(0)]; bad=0; cnt=0
for a,b in itertools.combinations(DIR,2):
    for c,d in itertools.product(DIR,repeat=2):
        for h in H:
            N=[(k+h)*x+(k-h)*y for x,y in zip(a,b)]
            for h2 in {h,-h}:
                if N==[(k+h2)*x+(k-h2)*y for x,y in zip(c,d)]:
                    cnt+=1; bad+=not(h==0 or ((a,b,h)==(c,d,h2) or (a,b,h)==(d,c,-h2)))
print('pairs of groups with equal sums',cnt,', exceptions',bad)
# possible sums on the split cycles when there are six cycles
for d in range(1,7): print('split cycles',d,': sums of the split entries',sorted({s for s in range(-d,d+1,2) if s%3==0 and abs(s)//3<=6-d and (s//3-(6-d))%2==0}))
