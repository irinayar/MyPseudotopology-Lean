# exact check of every number in Steps 5 and 6 of the proof of S(n) >= n+5
from fractions import Fraction as F
import random
for v in range(4,3000):
    s=F(v+1,v)
    if v<=6: assert 8-F(2,v)>7>=v+1
    else: assert (4*v-1)*F(2,5*v+7)>s and 3*v*v-14*v-7>0
    assert (3*v-2)*F(9,20*v+29)>F(1,v) and F(2*v-2,2*v+3)>F(1,v)
    if v>=9: assert (3*v-1)*F(9,20*v+29)>s and 7*v*v-58*v-29>0
    if v>=7: assert F(2*v-3,v+2)>s and v*v-6*v-2>0
    if v>=5: assert F(v-2,v*v+1)>F(1,2*v)
    if v>=9: assert F(2*(v-1)**2,2*v*v+(v-1)**2)+F((v-3)*(v-2),(v+2)*(v-1))>1
for r,W,a,b in ((F(7,5),4,1,1),(F(29,20),3,5,6),(F(3,2),2,1,1)):
    assert (2*a-b)**2>=W*((2*a*a+b*b)*r-4*a*b) and 4>=2*W*(r-1); print("Step 4",r,(2*a-b)**2,W*((2*a*a+b*b)*r-4*a*b))
a=F(1,5)+19*F(9,169); b=20*F(9,169)+F(4,35); print(float(a),float(b)); assert a>F(121,100) and b>F(117,100)>F(8,7)
assert 3-F(14,5)==F(1,5) and F(2,5)+13*F(9,129)>F(13,10)
assert F(9,7)>F(6,5) and F(8,7)+F(1,13)>F(121,100) and F(16,13)>F(6,5) and F(6,7)+F(2,13)+F(1,5)>F(121,100) and 1-F(28,5)/7==F(1,5)
def sol(mu,t): return [(i,j,l,m) for i in range(1,t*mu) for j in range(1,t*mu) for l in range(t*mu) for m in range(l,t*mu) if i+j+l+m==t*mu and i*j-l*m==t]
print("nu=7",sol(6,1)); print("nu=5",sol(4,1),sol(4,2))
assert 1-4*F(5,54)==F(17,27) and F(144,98+72)==F(72,85)>F(17,27) and F(50,74)==F(25,37)>F(67,100)>F(17,27)
assert 1-2*F(3,28)==F(11,14) and F(96,98)>F(11,14) and F(42,46)==F(21,23)>F(11,14) and F(18,34)+F(10,30)>F(86,100)
x=1-F(18,34)-F(2,26)-F(3,28); print(float(x),float(25*x/(1-x))); assert x<F(29,100) and 25*F(29,100)/F(71,100)<F(103,10)
rho=lambda z:F(z)/(25+F(z)); t=4*rho(3)+rho(F(1,3))+rho(27); print(float(t)); assert rho(F(1,3))==F(1,76) and t<F(97,100)
q=lambda:F(random.randint(1,60),random.randint(1,12))
for _ in range(3000):
    N,X,Y,K,a,d=(q() for _ in range(6))
    assert (X*(N+Y)+Y*(N+X))*(N+K)-2*K*(N+X)*(N+Y)==N*(N-K)*(X+Y-2*K)+2*N*(X*Y-K*K)
    S=(a+d)**2; assert (a*a*(N+d*d)+d*d*(N+a*a))*(2*N+S)-S*(N+a*a)*(N+d*d)==N*N*(a-d)**2+a*a*d*d*(4*N+S)
print("all right")
