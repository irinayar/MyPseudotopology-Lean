# checks for the bound with H_k (n = 2 mod 4)
from fractions import Fraction as F
from math import log2,floor,log10,log
import random
H={6:732}
for j in range(6,16): H[j+1]=H[j]*(H[j]+1)
N={0:1,1:2}
for t in range(1,14): N[t+1]=N[t]*(N[t]+1)
# comparison sequence
for d in range(6,13):
    z=[F(1,3)]*5+[F(81,244)]+[F(1,H[j]+1) for j in range(6,d)]
    zeta=F(1,H[d]); assert sum(z)+zeta==2 and all(a>=b for a,b in zip(z,z[1:]))
    for r in range(6,d+1):
        p=F(1)
        for a in z[:r]: p*=a
        assert sum(z[r:])+zeta==p
def ll(x): return log2(x.bit_length()-1+log2(x/2**(x.bit_length()-1))) if x.bit_length()<1000 else log2(x.bit_length()+log2((x>>(x.bit_length()-60))/2**60))
print("c-1 =",[14-ll(H[14])-1,15-ll(H[15])-1]," gamma=",[12-ll(N[12]),13-ll(N[13])])
# minimal eta for a decreasing sequence with caps 1/3: random search
def eta(b):
    s=sum(b); m=2-s; p=1.
    for x in b: 
        p*=x; s-=x; m=max(m,p-s)
    return m
random.seed(1)
for d in (4,5,6,7):
    best=9
    for rep in range(60):
        b=sorted([random.random()/3 if random.random()<.5 else 1/3-random.random()*.02 for _ in range(d)],reverse=True); e=eta(b); st=.1
        for it in range(6000):
            c=sorted([min(1/3,max(1e-15,x*(1+random.gauss(0,st)))) if random.random()<.6 else x for x in b],reverse=True); f=eta(c)
            if f<=e: b,e=c,f
            else: st=max(st*.998,1e-9)
        best=min(best,e)
    print(d,"min eta found",best,"bound",1/H[d] if d>5 else 1/3)
# thresholds: 1/H_k <= k/R + (2/n)(2k+1+floor(k log2 R)) ; largest n allowed for k, best R=c*k*H_k
def lg(R): return R.bit_length()-1+log2((R>>max(0,R.bit_length()-60))/2**min(59,R.bit_length()-1)) if R>1 else 0
def lim(k,h):
    b=None
    for c in range(12,400,2):
        R=c*k*h//10
        if R<=k*h: continue
        L=2*k+1+floor(k*lg(R)+1e-9); n=2*L*R*h//(R-k*h)
        if b is None or n<b[0]: b=(n,c/10,L)
    return b
for k in range(6,14):
    a=lim(k,H[k]); o=lim(k,N[k-1]); print(k,"new n <= 10^%.4f"%(len(str(a[0]))-1+log10(int(str(a[0])[:15])/10**(min(15,len(str(a[0])))-1))),a[1:],"old 10^%d"%(len(str(o[0]))))
R=438*H[11]; k=11; L=2*k+1+floor(k*lg(R)+1e-9); n=2*L*R*H[k]//(R-k*H[k]); print("R=438H_11:",n<10**96,len(str(n)),2*L*438/(427))
