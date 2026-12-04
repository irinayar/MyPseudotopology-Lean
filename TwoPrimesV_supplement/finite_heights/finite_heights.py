from itertools import combinations,product
from math import lcm
from fractions import Fraction as Q
import json

def floorlog(x,p):
    n=0
    while p**(n+1)<=x:n+=1
    return n

def digits_to_int(ds,p):
    a=0
    for d in ds:a=a*p+d
    return a

def marked_intervals(p,A,B,K,kind,D):
    n,N=floorlog(A,p),floorlog(B,p)
    m=N-n+(kind=='DC')
    q=p**(n+m); unit=D//q
    tails=[]
    for k in range(min(K,N-n)+1):
        for pos in combinations(range(N-n),k):
            if kind=='NZ':
                for val in product(range(1,p),repeat=k):
                    ds=[0]*m
                    for j,d in zip(pos,val):ds[j]=d
                    tails.append((digits_to_int(ds,p),k))
            else:
                for a in range(p):
                    for val in product(range(1,p),repeat=k):
                        ds=[a]
                        changes=dict(zip(pos,val))
                        for j in range(N-n):ds.append((ds[-1]+changes.get(j,0))%p)
                        tails.append((digits_to_int(ds,p),k))
    tails.sort()
    assert len({t for t,k in tails})==len(tails)
    return [((i*p**m+t)*unit,(i*p**m+t+1)*unit,k) for i in range(p**n) for t,k in tails]

def intersect(a,b,K):
    i=j=0;out=[]
    while i<len(a) and j<len(b):
        x,y,k=a[i];u,v,l=b[j]
        if max(x,u)<min(y,v) and k+l<=K:out.append((max(x,u),min(y,v),k+l))
        if y<=v:i+=1
        if v<=y:j+=1
    return out

def supremum(a,b,D,L):
    # Integer denominator D is divisible by 2L; maximum distance on closure.
    step=D//L;mid=step//2
    if (a-mid+step-1)//step <= (b-mid)//step:return Q(1,2*L)
    return Q(max(min(a%step,step-a%step),min(b%step,step-b%step)),D)
# Exhaustive direct digit extraction controls, independent of tail generator.
controls=0
for p in (2,3,5):
    for A,B in ((4,32),(5,64),(8,128)):
        n,N=floorlog(A,p),floorlog(B,p)
        for kind in ('NZ','DC'):
            q=p**(N+(kind=='DC'))
            for K in range(3):
                got=marked_intervals(p,A,B,K,kind,q)
                want=[]
                for j in range(q):
                    ds=[];a=j
                    for _ in range(N+(kind=='DC')):a,d=divmod(a,p);ds.append(d)
                    ds=ds[::-1]
                    k=sum(d!=0 for d in ds[n:N]) if kind=='NZ' else sum(ds[i]!=ds[i+1] for i in range(n,N))
                    if k<=K:want.append((j,j+1,k))
                assert got==want,(p,A,B,kind,K)
                controls+=1
rows=[]
for ps in [(2,3),(2,3,5),(6,10,21),(6,10,15)]:
    for m in range(1,4 if ps[0]==2 else 3):
        A,B=2**(4*m),2**(10*m)
        for kind in ['NZ','DC']:
            L=1 if kind=='NZ' else lcm(*(p-1 for p in ps))
            D=lcm(2*L,*(p**(floorlog(B,p)+(kind=='DC')) for p in ps))
            for K in range(3 if m==1 else 2):
                aa=[(0,D,0)]
                for p in ps:aa=intersect(aa,marked_intervals(p,A,B,K,kind,D),K)
                mx=max((supremum(a,b,D,L) for a,b,k in aa),default=Q(0))
                cap=Q(max(ps),2**(9*m))
                witness=None
                for a,b,k in aa:
                    # If supremum is strictly above cap, an interior rational can be chosen;
                    # the midpoint is just a convenient candidate here.
                    x=Q(a+b,2*D); y=x*L; rem=y-(y.numerator//y.denominator)
                    if min(rem,1-rem)/L>cap:
                        witness=str(x);break
                rows.append(dict(witness=witness,bases=ps,m=m,kind=kind,K=K,intervals=len(aa),sup=str(mx),cap=str(cap),ratio=str(mx/cap),pass_finite=mx<=cap))
print(json.dumps(rows,indent=2))
print('controls',controls)
print('cases',len(rows),'finite passes',sum(r['pass_finite'] for r in rows),'finite failures',sum(not r['pass_finite'] for r in rows))
