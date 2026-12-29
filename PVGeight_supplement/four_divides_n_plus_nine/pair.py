# exact identities of the pair lemma, and the agreement counts on explicit laws' level
from fractions import Fraction as F
for v in range(2,2001):
    n=4*v; M=F(n,(n-1)*(n+4))
    assert F(n-2,4*(n-1))/M>v
    assert 2*v+2-F(n-2,2*(n-1))/M==1+F(1,v)
    assert F(n,4*(n-1))==(v+1)*M
    assert (v-F(1,v))*M==F(v-1,n-1)
    h=2*v-2
    assert F(n-h,h*(n-1))==F(v+1,(v-1)*(n-1))
    assert (F(v-1,n-1)>F(v+1,(v-1)*(n-1)))==(v>=4)
    assert (4*v-1)*(2*v+3)==(4*v+7)*(2*v-1)+4
    assert (4*v-1)*(2*v+3)+(2*v-1)-(4*v+8)*(2*v-1)==4
print("ok")
