from fractions import Fraction as Q
from itertools import product
from math import gcd,lcm

def floor_power(p,H):
    k=0
    while p**(k+1)<=H:k+=1
    return k

def cylinders(p,n,N,K,kind):
    m=N-n+(kind=='DC')
    def rec(ds,k):
        if len(ds)==m:
            yield ds,k;return
        for d in range(p):
            j=k+((d!=ds[-1]) if ds else 0) if kind=='DC' else k+(d!=0)
            if j<=K:yield from rec(ds+[d],j)
    # all tested m positive, lexicographic suffix
    assert m>0
    suffix=[]
    for ds,k in rec([],0):
        v=0
        for d in ds:v=v*p+d
        suffix.append((v,k))
    B=p**m; D=p**(n+m)
    return [(Q(a*B+v,D),Q(a*B+v+1,D),k) for a in range(p**n) for v,k in suffix]

def dist(x,g):
    y=x*g;r=y-y.numerator//y.denominator
    return min(r,1-r)/g

def supremum(a,b,g):
    # closed interval sup, even when right endpoint excluded
    y=a*g-Q(1,2); j=-((-y.numerator)//y.denominator)
    if Q(2*j+1,2*g)<=b:return Q(1,2*g),Q(2*j+1,2*g)
    return max((dist(x,g),x) for x in (a,b))

def marks(x,p,n,N,kind):
    ds=[];x=x%1
    for _ in range(N+1):
        x*=p;d=x.numerator//x.denominator;ds.append(d);x-=d
    return sum(ds[i]!=ds[i+1] for i in range(n,N)) if kind=='DC' else sum(d!=0 for d in ds[n:N])

def check(p,q,m,K,kind):
    R=Q(7,4); beta=Q(3,2)
    ns=[floor_power(a,2**m) for a in (p,q)];Ns=[floor_power(a,2**int(R*m)) for a in (p,q)]
    if min(N-n for n,N in zip(ns,Ns))<=0:return
    A,B=[cylinders(a,n,N,K,kind) for a,n,N in zip((p,q),ns,Ns)]
    g=gcd(p**Ns[0],q**Ns[1])*(lcm(p-1,q-1) if kind=='DC' else 1)
    i=j=count=0;maxd=Q(0);witness=None;bound=Q(max(p,q),2**int(beta*m));bad=None
    while i<len(A) and j<len(B):
        a,b,k=A[i];c,d,l=B[j];lo=max(a,c);hi=min(b,d)
        if lo<hi and k+l<=K:
            count+=1; val,x=supremum(lo,hi,g)
            if val>maxd:maxd=val;witness=(lo,hi,x)
            if val>bound and bad is None:
                # move from maximizing endpoint into interior with a strictly positive margin
                x=(x*1023+(lo+hi)/2)/1024
                if dist(x,g)>bound:
                    assert sum(marks(x,a,n,N,kind) for a,n,N in zip((p,q),ns,Ns))<=K
                    bad=x
        if b<=d:i+=1
        if d<=b:j+=1
    print(p,q,m,K,kind,'n,N',ns,Ns,'grid',g,'atoms',count,'sup',maxd,'bound',bound,'PASS' if maxd<=bound else 'FAIL finite','witness',bad,flush=True)

for p,q in [(6,10),(2,4),(2,3)]:
    # R=7/4 below coprime T*=2; use (2,3) only as out-of-hypothesis regression
    for m in [4,8,12]:
        for K in [0,1]:
            for kind in ['DC','NZ']:check(p,q,m,K,kind)
