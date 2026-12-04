from fractions import Fraction as F
from math import isqrt,gcd
from decimal import Decimal,localcontext
D=26881171418161354484126255515800135873611119
m=8057304185093168797446471875755262502976458775
n=2507906556890199509233030291601785283693578851
# Rational enclosure of exp(100): tail ratios after the first omitted term
# are <=100/502. This separately checks the article's D description.
term=F(1); partial=term
for j in range(1,501):
    term*=F(100,j); partial+=term
first_omitted=term*F(100,501)
assert D-1<partial and partial+first_omitted/(1-F(100,502))<D
p,q,N,M=11,2,101,187
u,v=p**((N-1)**2),q**((M-1)**2)
def ceilroot5(t):
    # Newton iteration from an upper bound; final integer inequalities are checked.
    x=1<<((t.bit_length()+4)//5)
    while True:
        y=(4*x+t//x**4)//5
        if y>=x:break
        x=y
    while x**5<t:x+=1
    while (x-1)**5>=t:x-=1
    assert (x-1)**5<t<=x**5
    return x
T=D**3*max(u,v)**4*min(p**(N*N),q**(M*M))
X=ceilroot5(T)
def hull(b,k):return sum(b**((j-1)**2)*(b**(2*j-1)//D) for j in range(1,k+1))
UA,UB=hull(p,N-1),hull(q,M-1)
JA=min(p**(2*N-1)//D,(X+UA)//u)
JB=min(q**(2*M-1)//D,(X+UB)//v)
a,b=JA+1,JB+1
assert gcd(D,22)==1 and D>=5
assert D*UA<u and D*UB<v
assert JA>=D and JB>=D
assert D*X<min(p**(N*N),q**(M*M))
assert X>=D*max(u,v)
P,Q=sorted([u*a,v*b]); W=2*(UA+UB); h,hp=sorted([UA,UB])
H0=F(3*hp-h,6*hp*hp)
A0=F(4*P*W-max(W-Q+P,0)**2+max(W-P-Q,0)**2,u*v)
G=max(F(m,a),F(n,b),F(abs(m*u-n*v),W))
C0=F(2*X*(3*Q-P),3*Q*Q)
Cl=C0-F(2*X*W,Q*Q)
# Aeff = Ccont*a*b/(2XH0), so Gamma = Ccont + k*(2sqrt(A0)+1+2/lambda).
k=F(2*X)*H0/(a*b)
scale=10**18
s=isqrt(A0.numerator*scale**2//A0.denominator)
slo,shi=F(s,scale),F(s+1,scale)
assert slo*slo<=A0<shi*shi
lower=Cl+k*(2*slo+1+2/G)
assert lower>F(13486,10000)
# Exact continued-fraction scan (optional corroboration; lower proof does not need it).
def gauge(i,j):return max(F(abs(i),a),F(abs(j),b),F(abs(i*u-j*v),W))
# convergents for v/u -> (numerator,denominator)
z,t=v,u; p0,p1=0,1; q0,q1=1,0; best=gauge(1,0); witness=(1,0); count=0
if gauge(0,1)<best:best,witness=gauge(0,1),(0,1)
while t:
    c,z,t=z//t,t,z%t
    p0,p1=p1,c*p1+p0; q0,q1=q1,c*q1+q0
    count+=1
    if F(p1,a)>=best or F(q1,b)>=best:break
    val=gauge(p1,q1)
    if val<best:best,witness=val,(p1,q1)
upper=C0+k*(2*shi+1+2/best)
assert best<=G and lower<=upper
with localcontext() as ctx:
    ctx.prec=50
    def dec(x):return str(Decimal(x.numerator)/Decimal(x.denominator))
    # report outward decimal enclosures via integers (not decimal rounding)
    def enclosure(x,d=15):
        s=10**d; k=x.numerator*s//x.denominator
        return f'[{k}/{s}, {k+1}/{s})'
    print('D=',D,'gcd(D,22)=',gcd(D,22),'ceil(exp(100)) verified by rational series')
    print('X bits=',X.bit_length(),'exact fifth-root ceiling verified')
    print('JA=',JA,'JB=',JB)
    print('UA bits=',UA.bit_length(),'UB bits=',UB.bit_length())
    print('G components=',*[dec(x) for x in [F(m,a),F(n,b),F(abs(m*u-n*v),W)]])
    print('G=',dec(G)); print('A0=',dec(A0)); print('Ccont lower=',dec(Cl),'upper=',dec(C0))
    print('Aeff at Ccont lower=',dec(Cl/k))
    print('sqrt(A0) floor at 10^18=',s)
    print('Gamma lower=',dec(lower),enclosure(lower)); print('lower margin=',dec(lower-F(13486,10000)))
    print('CF candidates=',count,'witness=',witness,'G equals min=',G==best)
    print('Gamma upper (conditional only on convergent lemma)=',dec(upper),enclosure(upper))
