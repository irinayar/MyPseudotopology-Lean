# test of the counting argument for 4 | n on explicit laws
from fractions import Fraction as F
from itertools import combinations
def syl(k):
    H=[[1]]
    while len(H)<k: H=[r+r for r in H]+[r+[-a for a in r] for r in H]
    return H
def pal(q):
    sq={i*i%q for i in range(1,q)}; c=lambda a:0 if a%q==0 else (1 if a%q in sq else -1)
    return [[1]*(q+1)]+[[1]+[(-1 if i==j else c(j-i)) for j in range(q)] for i in range(q)]
H={4:syl(4),8:syl(8),16:syl(16),12:pal(11)}
for k,h in H.items():
    assert all(sum(a*b for a,b in zip(h[i],h[j]))==(k if i==j else 0) for i in range(k) for j in range(k)),k
def rows(m):
    k=min(x for x in H if x>m); cols=list(range(1,m+1)); h=[[r[c] for c in range(m+1)] for r in H[k]]
    # columns 1..m after normalising column 0
    return [tuple(r[0]*r[c] for c in cols) for r in h]
def dbl(law,m):
    out={}
    R=rows(m)
    for u in R:
        x=u+tuple(-a for a in u); out[x]=out.get(x,0)+F(m,2*m-1)/len(R)
    for y,p in law.items(): out[y+y]=out.get(y+y,0)+F(m-1,2*m-1)*p
    return out
def odd(m,C):
    out={}; R=rows(m)
    for u in R: x=u+tuple(-a for a in u); out[x]=out.get(x,0)+F(m-1,2*m-1)/len(R)
    for j in range(m):
        for e in (1,-1):
            a=[C[j][i] if i!=j else e for i in range(m)]; b=[C[j][i] if i!=j else -e for i in range(m)]
            x=tuple(a+b); out[x]=out.get(x,0)+F(m,2*m-1)/(2*m)
    return out
def core(q):
    sq={i*i%q for i in range(1,q)}; return [[0 if i==j else (1 if (j-i)%q in sq else -1) for j in range(q)] for i in range(q)]
L={}
L[4]={tuple(1 if i in c else -1 for i in range(4)):F(1,6) for c in combinations(range(4),2)}
L[6]=odd(3,core(3)); L[10]=odd(5,core(5)); L[14]=odd(7,core(7))
for m in (4,6,8,10,12,14): L[2*m]=dbl(L[m],m)
def chk(n,l):
    assert sum(l.values())==1
    for a in range(n):
        assert sum(p*x[a] for x,p in l.items())==0
        for b in range(a): assert sum(p*x[a]*x[b] for x,p in l.items())==F(-1,n-1)
for n in (8,12,16,20,24,28):
    l=L[n]; chk(n,l); v=n//4; T=F((n-1)*(n+4),n); X=list(l); dot=lambda x,y:sum(a*b for a,b in zip(x,y))
    q={x:l[x]*T for x in X}; assert max(q.values())<=1
    iso=[x for x in X if all(dot(x,y) in(0,-4) for y in X if y!=x)]; assert set(iso)=={x for x in X if q[x]==1}
    mn=[99]*4
    for a in range(n):
        for b in range(n):
            if a!=b:
                for i,(e,f) in enumerate(((1,1),(-1,-1),(1,-1))):
                    c=[x for x in X if x[a]==e and x[b]==f]; assert sum(q[x] for x in c)==(v+F(1,2)-F(2,n) if i<2 else v+1)
                    mn[i]=min(mn[i],len(c))
    beta=[sum(dot(x,y)==-4 for y in X) for x in iso]
    print(n,"patterns",len(X),"n+6 =",n+6,"isolated",len(iso),"betas",sorted(set(beta)),"nu",v,"min classes",mn[:3])
