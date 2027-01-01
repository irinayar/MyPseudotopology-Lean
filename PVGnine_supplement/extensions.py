"""Checks of the explicit growth bound, the bound for subspaces, and the additions on ordered sites and reports in PVGnine.
python extensions.py      Standard library only.  The statements have proofs by hand; this is only a check."""
import random
from itertools import combinations,product
from fractions import Fraction as Fr
from math import log2,log,comb,sqrt
from collections import defaultdict
R=random.Random(20270101)
# 1. explicit growth bound
def chain(a,steps):
    for _ in range(steps): a*=a+1
    return a
def B(g,k):
    A=chain(2,k-4) if g==4 else chain(732,k-6); L=log2(A)
    return log2(2*g)+L+log2(2*k+1+k*(log2(2*k)+L))
assert chain(2,2)==42
for g in (4,2):
    print('g =',g,' log2 B_11 = %.4f  constant %.4f'%(B(g,11),10-log2(B(g,11))),' B_(k+1) <= B_k^2 for k = 11..16:',all(B(g,k+1)<=2*B(g,k) for k in range(11,17)))
print('small n:',{n:round(s-n-log2(log2(n)),3) for n,s in {6:10,8:14,10:18,12:18,14:22}.items()},' log2 log2 10^57 = %.4f'%log2(57*log2(10)))
# 2. subspaces
def rank(M):
    M=[list(map(Fr,r)) for r in M]; r=0
    for c in range(len(M[0]) if M else 0):
        k=next((i for i in range(r,len(M)) if M[i][c]),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r]
        for i in range(r+1,len(M)):
            if M[i][c]: q=M[i][c]/M[r][c]; M[i]=[a-q*b for a,b in zip(M[i],M[r])]
        r+=1
    return r
TEN='''++++---+-- +++-+----+ ++-++---+- ++---+-+-+ +-++-+--+- +-+---+-++ +--+-++--+ +---++++-- +---+-+++- -++-+++---
-++---+++- -+-+-++-+- -+-+--++-+ -+--++--++ --++++-+-- --+++-+--+ --+--+-+++ ---++--+++'''.split()
ten={tuple(1 if c=='+' else -1 for c in t):Fr(1,18) for t in TEN}
had=[tuple((-1)**bin(a&b).count('1') for b in range(1,8)) for a in range(8)]
six=None
for c in product((0,1),repeat=10):
    d=[tuple((1 if (i in t)!=bool(e) else -1) for i in range(6)) for t,e in zip([t for t in combinations(range(6),3) if 0 in t],c)]
    if all(sum(x[i] for x in d)==0 for i in range(6)): six=d; break
twelve={tuple(u[:6])+tuple(-a for a in u[:6]):Fr(3,44) for u in had}; twelve.update({v+v:Fr(1,22) for v in six})
qr={1,2,4}; fourteen={u+tuple(-a for a in u):Fr(6,13)/8 for u in had}
for i in range(7):
    c=[0 if i==j else (1 if (j-i)%7 in qr else -1) for j in range(7)]
    for s in (1,-1): fourteen[tuple(c[j] or s for j in range(7))+tuple(c[j] or -s for j in range(7))]=Fr(1,26)
for L in (ten,twelve,fourteen):
    n=len(next(iter(L))); assert sum(L.values())==1 and all(sum(x)==0 for x in L)
    for i,j in combinations(range(n),2): assert sum(p*x[i]*x[j] for x,p in L.items())==Fr(-1,n-1)
    X=list(L); equal=0; best=Fr(0); cnt=0
    for _ in range(600):
        K=R.sample(X,R.randint(1,n-3)) if R.random()<.5 else [x for x in X if all(x[i]==x[j]*s for i,j,s in pairs)] if (pairs:=[(*R.sample(range(n),2),R.choice((1,-1))) for _ in range(R.randint(1,2))]) else []
        if not K: continue
        rho=rank(K); mass=sum(p for x,p in L.items() if x in K or rank(K+[x])==rho); cnt+=1
        assert mass<=Fr(rho,n-1); equal+=mass==Fr(rho,n-1) and rho<n-1
        if n%4==2: assert mass<=(Fr(n*n*rho,n-1)-4)/(n*n-4)
    for p0 in set(L.values()):
        eta=p0*(n-1)
        if eta<1: assert sum(p<=p0 for p in L.values())<=(len(L)-n+1)/(1-eta)
    print('subspaces,',n,'sites:',cnt,'spans tested, equality with rho < n-1 in',equal)
V=[x for x in twelve if x[0]==x[6]]; print('twelve sites, patterns (v,v): dimension',rank(V),'probability',sum(twelve[x] for x in V))
# 3. closest law with independent bits, perturbed
tests=0
for _ in range(400):
    n=R.randint(2,4); E=[(i,j) for i,j in combinations(range(n),2) if R.random()<.5]
    for a,b,c in combinations(range(n),3):
        if (a,b) in E and (b,c) in E and (a,c) not in E: E.append((a,c))
    cov=[(a,b) for a,b in E if not any((a,c) in E and (c,b) in E for c in range(n))]
    lg=[x for x in product((0,1),repeat=n) if all(x[a]<=x[b] for a,b in cov)]
    fv=[[R.uniform(.05,1) for _ in 'ab'] for _ in range(n)]; fe={e:[[R.uniform(.1,1) for _ in 'ab'] for _ in 'ab'] for e in cov}
    def w(x):
        p=1.
        for i in range(n): p*=fv[i][x[i]]
        for a,b in cov: p*=fe[a,b][x[a]][x[b]]
        return p
    P0={x:w(x) for x in lg}; z=sum(P0.values()); P0={x:p/z for x,p in P0.items()}
    faces=[]
    for W in range(1<<n):
        for base in product((0,1),repeat=n):
            if any(base[i] and W>>i&1 for i in range(n)): continue
            F=frozenset(tuple(x[i] if W>>i&1 else base[i] for i in range(n)) for x in product((0,1),repeat=n))
            if all(x in P0 for x in F): faces.append(F)
    m=lambda F:sum(P0[x] for x in F); F=max(faces,key=m); other=[G for G in faces if not G<=F]
    if not other: continue
    d=log2(m(F)/max(map(m,other)))*.999
    if d<=0: continue
    g={x:R.choice((0,d,R.uniform(0,d))) for x in lg}; P={x:P0[x]*2**g[x] for x in lg}; z=sum(P.values()); P={x:p/z for x,p in P.items()}
    good=sum(P0[x]/m(F)*log2(P0[x]/m(F)/P[x]) for x in F)
    for G in other:
        free=[i for i in range(n) if len({x[i] for x in G})==2]
        for _ in range(5):
            q={i:R.uniform(.01,.99) for i in free}; D=0
            for x in G:
                p=1.
                for i in free: p*=q[i] if x[i] else 1-q[i]
                D+=p*log2(p/P[x])
            assert D>good; tests+=1
        D=sum(P0[x]/m(G)*log2(P0[x]/m(G)/P[x]) for x in G); assert D>good; tests+=1
print('perturbed closest law:',tests,'laws on other faces, all worse')
# 4. nesting
h=lambda p:0. if p in(0,1) else -p*log2(p)-(1-p)*log2(1-p)
def joint(ps):
    c=[0]+sorted(ps)+[1]; return -sum((b-a)*log2(b-a) for a,b in zip(c,c[1:]) if b>a)
worst=9
for _ in range(20000):
    n=R.randint(2,6); s=R.choice((.5,.1,.01)); ps=[.5+R.uniform(-s,s) for _ in range(n)]
    if R.random()<.3: ps=[ps[0]]*n
    eps=n-1-(sum(map(h,ps))-joint(ps)); V=sum((p-.5)**2 for p in ps); right=n*log(2)/(n-1)*eps
    assert 2*V+4*V*V/(3*n)<=right+1e-12
    if V>1e-4: worst=min(worst,right/(2*V+4*V*V/(3*n)))
print('nesting: smallest quotient of the two sides %.6f'%worst)
# 5. several paths, directly from the law of the reports
for lens in ((2,2),(1,2,2),(1,2,2,2),(2,2,2)):
    nv=2+sum(l-1 for l in lens); ed=[];k=2;rs=[];rel=[]
    for l in lens:
        vs=[0]+list(range(k,k+l-1))+[1]; k+=l-1; r=Fr(1)
        for a,b in zip(vs,vs[1:]): ed.append((a,b)); rel.append(Fr(R.randint(0,10),10)); r*=rel[-1]
        rs.append(r)
    P=defaultdict(Fr)
    for x in product((1,-1),repeat=nv-1):
        x=(1,)+x
        for e in product((1,-1),repeat=len(ed)):
            p=Fr(1,2**(nv-1))
            for s,r in zip(e,rel): p*=(1+s*r)/2
            P[tuple(x[a]*x[b]*s for (a,b),s in zip(ed,e))]+=p
    chi=2**len(ed)*sum(p*p for p in P.values())-1; a=b=Fr(1)
    for r in rs: a*=1+r*r; b*=1-r*r
    assert chi==(a+b)/2-1
print('several paths: chi-square distance agrees for 2, 3 and 4 paths, in fractions')
# 6. three readers
for _ in range(20000):
    a=[R.uniform(.01,1) for _ in range(3)]; e=R.uniform(0,.9); u,v,w=a[0]*a[1],a[0]*a[2],a[1]*a[2]; f=lambda:1+R.choice((-e,e,R.uniform(-e,e)))
    q=sqrt(u*f()*v*f()/(w*f()))/a[0]; assert (1-e)/sqrt(1+e)-1e-12<=q<=(1+e)/sqrt(1-e)+1e-12
print('three readers: factor for 0.01 between %.4f and %.4f'%(.99/sqrt(1.01),1.01/sqrt(.99)))
# 7. missing reports: direct construction at the two ends, impossible outside
for _ in range(2000):
    r0=Fr(R.randint(0,20),20); Y=list(product((1,-1),repeat=3)); par=lambda y:y[0]*y[1]*y[2]
    pi={y:(1+r0*par(y))/8*Fr(R.randint(0,8),8) for y in Y}; lo=max(Fr(0),8*max(pi[y] for y in Y if par(y)==1)-1); hi=min(Fr(1),1-8*max(pi[y] for y in Y if par(y)==-1))
    ok=lambda r:all(pi[y]<=(1+r*par(y))/8 for y in Y)
    assert lo<=r0<=hi and ok(lo) and ok(hi) and (hi==1 or not ok(hi+Fr(1,1000))) and (lo==0 or not ok(lo-Fr(1,1000)))
print('missing reports: 2000 random cases')
# 8. pins on a path
def gain(m,s,U):  # expected number of components with a pin, directly
    t=Fr(0)
    for e in product((0,1),repeat=m-1):
        p=Fr(1); c=[0]
        for x,q in zip(e,s): p*=q if x else 1-q; c.append(c[-1]+(not x))
        t+=p*len({c[j] for j in U})
    return t
for _ in range(40):
    m=R.randint(2,7); s=[Fr(R.randint(0,6),6) for _ in range(m-1)]
    if R.random()<.5: s=[Fr(R.randint(1,5),6)]*(m-1)
    D={(1,j):Fr(1) for j in range(m)}
    for k in range(2,m+1):
        for j in range(k-1,m):
            best=None
            for i in range(k-2,j):
                p=Fr(1)
                for q in s[i:j]: p*=q
                c=D[k-1,i]+1-p; best=c if best is None or c>best else best
            D[k,j]=best
        G={U:gain(m,s,U) for U in combinations(range(m),k)}; top=max(G.values()); assert top==max(D[k,j] for j in range(k-1,m))
        if len(set(s))==1 and 0<s[0]<1:
            bal={U for U in G if U[0]==0 and U[-1]==m-1 and max(b-a for a,b in zip(U,U[1:]))-min(b-a for a,b in zip(U,U[1:]))<=1}
            assert {U for U in G if G[U]==top}==bal
print('pins on a path: recurrence and best sets agree;  seven vertices:',gain(7,[Fr(1,2)]*6,(0,3,6)))
# 9. errors in the reports
ent=lambda d:-sum(p*log2(p) for p in d.values() if p>0)
for _ in range(300):
    n=R.randint(2,4); rows=R.randint(1,4); A=[[R.randint(0,1) for _ in range(n)] for _ in range(rows)]
    ed=[e for e in combinations(range(n),2) if R.random()<.5]; f=lambda x:tuple(sum(a*b for a,b in zip(r,x))%2 for r in A)
    dx=lambda x:tuple((x[a]+x[b])%2 for a,b in ed); add=lambda a,b:tuple((i+j)%2 for i,j in zip(a,b))
    cube=list(product((0,1),repeat=n)); L={f(x) for x in cube}; M={f(x) for x in cube if not any(dx(x))}
    w=[R.choice((0,0,R.random())) for _ in range(2**rows)]
    if sum(w)==0: continue
    E={y:p/sum(w) for y,p in zip(product((0,1),repeat=rows),w)}
    YZ=defaultdict(float);Y=defaultdict(float);Z=defaultdict(float);cM=defaultdict(float);cL=defaultdict(float)
    for x in cube:
        for e,p in E.items(): y=add(f(x),e); q=p/2**n; YZ[y,dx(x)]+=q; Y[y]+=q; Z[dx(x)]+=q
    for e,p in E.items(): cM[min(add(e,m) for m in M)]+=p; cL[min(add(e,m) for m in L)]+=p
    assert abs(ent(Y)+ent(Z)-ent(YZ)-(log2(len(L)/len(M))-ent(cM)+ent(cL)))<1e-9
print('errors in the reports: formula with two cosets agrees')
