from fractions import Fraction as F
# formula in part (b), twin vectors, 66 sites
for n in range(18,400,4):
    e=F(4,n-2);k=6-2*e
    for m in range(11):
        assert 19*k+(7-2*m)**2-(1-e)*(13-2*m)**2-24*m==-6+e*((13-2*m)**2-38)
    assert 10*k-60==-20*e and 4*k-28<0
    assert (-6+131*e<0)==(n>=90)
s=[21];t=[9]*5; assert 2*21-45==-3 and 2*9-21==-3
from comp import minev
print("66:",minev([21]+[9]*5,[1]+[-1]*5,[[0]*6]*6,66),"ok")
