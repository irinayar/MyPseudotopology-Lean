# Tests of the ingredients of the sharp growth bound.
import itertools,random
from fractions import Fraction as F
from math import log2,floor
random.seed(5)
def nsum(t):
    N=1
    for _ in range(t): N*=N+1
    return N
def chi(m): 
    S={i*i%m for i in range(1,m)}; return lambda a:0 if a%m==0 else 1 if a%m in S else -1
def had(p): # Paley, p=3 mod 4, first column 1
    c=chi(p); H=[[1]*(p+1)]+[[1]+[(-1 if a==b else c(b-a)) for b in range(p)] for a in range(p)]
    return H
def law_odd(m,p):
    H=had(p); c=chi(m); L=[]
    for h in H: L.append((tuple(h[1:m+1])+tuple(-v for v in h[1:m+1]),F(m-1,2*m-1)/len(H)))
    for j in range(m):
        for e in (1,-1):
            a=[c(j-i) for i in range(m)]; b=a[:]; a[j]=e; b[j]=-e; L.append((tuple(a+b),F(m,2*m-1)/(2*m)))
    return L
def dbl(L,p):
    m=len(L[0][0]); H=had(p)
    return [(tuple(h[1:m+1])+tuple(-v for v in h[1:m+1]),F(m,2*m-1)/len(H)) for h in H]+[(x+x,F(m-1,2*m-1)*w) for x,w in L]
def merge(L):
    d={}
    for x,w in L: d[x]=d.get(x,0)+w
    return list(d.items())
def solve(G,c): # exact; returns (det, c^T G^-1 c, solution)
    n=len(G); A=[[F(v) for v in r]+[F(c[i])] for i,r in enumerate(G)]; det=F(1)
    for i in range(n):
        if A[i][i]==0: return 0,None,None      # Gram matrices: zero pivot = singular
        det*=A[i][i]
        for j in range(n):
            if j!=i and A[j][i]: 
                f=A[j][i]/A[i][i]; A[j]=[a-f*b for a,b in zip(A[j],A[i])]
    s=[A[i][n]/A[i][i] for i in range(n)]; return det,sum(a*b for a,b in zip(c,s)),s
four=[(x,F(1,6)) for x in itertools.product((1,-1),repeat=4) if sum(x)==0]
laws={"4":four,"6":law_odd(3,3),"8":dbl(four,7),"14":law_odd(7,7),"22":law_odd(11,11),"12":dbl(law_odd(3,3),7),"16":dbl(dbl(four,7),11)}
for nm,L in laws.items():
    L=merge(L); n=len(L[0][0]); r=len(L); k=r-n+1; g=4 if n%4==0 else 2; lam=F(n,n-1); nu=F(n,g)
    X=[x for x,_ in L]; P=[w for _,w in L]; assert sum(P)==1 and all(sum(x)==0 for x in X)
    assert all(sum(p*x[i] for x,p in L)==0 for i in range(n)) and all(sum(p*x[i]*x[j] for x,p in L)==F(-1,n-1) for i in range(n) for j in range(i))
    dot=lambda i,j: (lam/P[i]-n)/g if i==j else F(-sum(a*b for a,b in zip(X[i],X[j])),g)
    G=[[dot(i,j) for j in range(r)] for i in range(r)]
    assert all(G[i][j].denominator==1 for i in range(r) for j in range(r) if i!=j)
    I=[i for i in range(r) if G[i][i].denominator==1]; bad=r-len(I); worst=None
    for _ in range(150 if r<30 else 50):
        B=random.sample(I,random.randint(0,min(k,len(I)))) if I else []
        det,u2,_s=solve([[G[i][j] for j in B] for i in B],[1]*len(B)) if B else (F(1),F(0),[])
        if det==0: continue
        assert g-u2>=1/det
        out=F(0)
        for x in range(r):
            if B:
                d,q,_s=solve([[G[i][j] for j in B] for i in B],[G[x][j] for j in B]); inside=(q==G[x][x])
            else: inside=False
            if not inside: out+=P[x]
        u=g-1/nu-u2; assert 0<=u<=g/lam*out
    print("law",nm,"sites: patterns",r,"k",k,"non-integral lengths",bad,"(a),(b) ok")
def L_(k,R): return 2*k+floor(k*log2(R)+1e-12)
def lim(k,g):
    N=nsum(k-g+1); best=None; R=k*N+1
    while R<400*k*N+50:
        e=F(1,N)-F(k,R)
        if e>0:
            v=(L_(k,R)+1)/e
            if best is None or v<best[0]: best=(v,R)
        R=R+max(1,R//60)
    return g*best[0],best[1]
for k in range(4,9):
    b,R=lim(k,4); print("4|n: n+k-1 patterns with k =",k,"need n <=",float(b),"R =",R," so S(n)>=n+%d from n ="%k, 4*(floor(b/4)+1))
for k in range(3,9):
    b,R=lim(k,1); print("general k",k,"n<=",float(b), "other bound:",(k+1)**(2**k-1) if k<6 else "(k+1)^(2^k-1)","N_k",nsum(k))
# the inequality for decreasing sequences: random search for violations
def check(g,d,it):
    N=nsum(d-g+1); mn=9
    z=[1.0]*(g-1); M=1
    for t in range(d-g+1): z.append(1/(M+1)); M*=M+1
    for _ in range(it):
        s=random.choice((0,.01,.1,.5)); y=sorted((min(1.0,max(1e-9,v*(1+random.gauss(0,s)))) for v in z),reverse=True) if random.random()<.7 else sorted((random.random()**random.randint(1,6) for _ in z),reverse=True)
        need=g-sum(y); p=1.0; tail=sum(y)
        for v in y: p*=v; tail-=v; need=max(need,p-tail)
        mn=min(mn,need*N)
    return mn
for g in (1,2,4):
    for d in range(max(1,g-1),g+4): print("lemma g",g,"d",d,"least eta*N found",round(check(g,d,20000),6))
