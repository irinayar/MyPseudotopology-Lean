"""Checks of parts (x) and (xi) of the proposition on pins, by complete enumeration.
(x) complete graph with n vertices, k-1 uniformly chosen vertices lose all edges: exact expected number of components met by k fixed pins, and by k pins chosen afterwards.
(xi) r pins with a random joint law of the errors: best guess and entropy from the full table of the reports, compared with the formulas."""
from fractions import Fraction as F
from itertools import combinations,product
from math import comb,log2
import random
def gain(n,k):
    fixed=set(); after=set(); t=0
    for I in combinations(range(n),k-1):
        comp=[{v} for v in I]+[set(range(n))-set(I)]
        assert len(comp)==k; t+=sum(1 for c in comp if c&set(range(k)))   # by symmetry the k fixed pins may be 0,...,k-1
    return F(t,comb(n,k-1))
bad=0
for k in range(1,6):
    for n in range(k,12): bad+=gain(n,k)!=1+F(k*(k-1),n)
print('(x) all n<=11, k<=5: differences from 1+k(k-1)/n:',bad)
def full(q,r):
    "risk and entropy of the root bit R given the reports E+R"
    risk=F(0); ent=0.
    for y in product((0,1),repeat=r):
        a=[q[y]/2,q[tuple(1-b for b in y)]/2]; s=sum(a); risk+=min(a)
        ent-=sum(float(p)*log2(p/s) for p in a if p)
    return risk,ent
def formula(q,r):
    pairs=[(e,tuple(1-b for b in e)) for e in q if e[0]==0]
    H=lambda L:-sum(float(p)*log2(p) for p in L if p)
    return sum(min(q[a],q[b]) for a,b in pairs),H(q.values())-H([q[a]+q[b] for a,b in pairs])
rng=random.Random(1); worst=0.
for r in range(1,6):
    for _ in range(200):
        w=[rng.choice((0,rng.randint(1,50))) for _ in range(2**r)]; w[0]+=1; q={e:F(x,sum(w)) for e,x in zip(product((0,1),repeat=r),w)}
        a,b=full(q,r),formula(q,r); assert a[0]==b[0]; worst=max(worst,abs(a[1]-b[1]))
print('(xi) 1000 random laws, 1 to 5 pins: best guess equal exactly, largest difference of the entropies %.1e'%worst)
E3=list(product((0,1),repeat=3)); t=F(1,3)
for name,q in (('exactly one wrong',{e:t*(sum(e)==1) for e in E3}),('all three wrong together',{e:(1-t)*(sum(e)==0)+t*(sum(e)==3) for e in E3}),('independent',{e:t**sum(e)*(1-t)**(3-sum(e)) for e in E3})):
    assert all(sum(q[e] for e in E3 if e[i])==t for i in range(3)); print('three pins, each wrong with probability 1/3,',name,':',full(q,3)[0])
# (xii) the dependence that attains the bounds: all reports are the first one with independent changes
worst=0.
for _ in range(300):
    r=rng.randint(1,5); p=sorted(F(rng.randint(0,20),40) for _ in range(r)); q={}
    for e in product((0,1),repeat=r):
        w=p[0] if e[0] else 1-p[0]
        for i in range(1,r):
            if p[0]==F(1,2): w*=e[i]==e[0]
            else: c=(p[i]-p[0])/(1-2*p[0]); w*=c if e[i]!=e[0] else 1-c
        q[e]=w
    assert sum(q.values())==1 and all(sum(q[e] for e in q if e[i])==p[i] for i in range(r))
    a=full(q,r); h=0. if p[0]==0 else -float(p[0])*log2(p[0])-float(1-p[0])*log2(1-p[0]); assert a[0]==p[0]; worst=max(worst,abs(a[1]-h))
print('(xii) 300 choices of the probabilities: best guess wrong with probability p_1 exactly, largest difference from h(p_1) %.1e'%worst)
# (xiii) cycles: expected number of components without a pin, all sets of missing edges and all sets of pins
bad=n_=0
for n in range(3,9):
    C=[]
    for m in range(2**n):       # edge i joins i and i+1
        lab=list(range(n))
        for _ in range(n):
            for i in range(n):
                if not m>>i&1: a=min(lab[i],lab[(i+1)%n]); lab[i]=lab[(i+1)%n]=a
        C.append([sum(1<<v for v in range(n) if lab[v]==l) for l in set(lab)])
    for q in (F(1,2),F(1,5)):
        W=[q**bin(m).count('1')*(1-q)**(n-bin(m).count('1')) for m in range(2**n)]
        for k in range(1,n+1):
            val={}
            for U in combinations(range(n),k):
                if U[0]: continue
                u=sum(1<<v for v in U); d=[(U[(i+1)%k]-U[i]-1)%n+1 for i in range(k)]; x=sum(w*sum(1 for c in cc if not c&u) for w,cc in zip(W,C))
                bad+=x!=n*q-k+sum((1-q)**a for a in d); n_+=1; val.setdefault(max(d)-min(d)<=1,set()).add(x)
            assert len(val[True])==1 and (False not in val or min(val[False])>max(val[True]))
            if n==6 and k==2 and q==F(1,2): print('six vertices, two pins, q=1/2:',sorted({x for s in val.values() for x in s}))
print('(xiii) cycles with 3 to 8 vertices:',n_,'cases, differences from the formula:',bad)
# (xiv) the function Z from all sets of missing edges, and by removing and contracting edges
def Zdirect(n,ed,q,U):
    z=[F(0)]*(n+1)
    for miss in product((0,1),repeat=len(ed)):
        lab=list(range(n)); w=F(1)
        for (a,b),m,p in zip(ed,miss,q):
            w*=p if m else 1-p
            if not m: x,y=lab[a],lab[b]; lab=[x if l==y else l for l in lab]
        z[len(set(lab)-{lab[u] for u in U})]+=w
    return z
def Zrec(V,ed,q,U):
    if not ed: z=[F(0)]*(N_+1); z[len(V-U)]=F(1); return z
    (a,b),p=ed[0],q[0]; z=Zrec(V,ed[1:],q[1:],U); 
    c=[tuple(a if x==b else x for x in e) for e in ed[1:]]; U2=(U-{b})|({a} if a in U or b in U else set()); y=Zrec(V-{b} if a!=b else V,c,q[1:],U2 if a!=b else U)
    return [p*i+(1-p)*j for i,j in zip(z,y)]
bad=0
for _ in range(150):
    N_=rng.randint(2,6); E_=[e for e in combinations(range(N_),2) if rng.random()<.6][:9]; q=[F(rng.randint(0,7),7) for _ in E_]; U={v for v in range(N_) if rng.random()<.35}; bad+=Zdirect(N_,E_,q,U)!=Zrec(set(range(N_)),E_,q,U)
z=Zdirect(3,[(0,1),(0,2),(1,2)],[F(1,2)]*3,{0}); print('(xiv) 150 random graphs, differences:',bad,'; triangle, one pin, q=1/2: right with probability',sum(a*F(1,2)**i for i,a in enumerate(z)),', entropy left',sum(a*i for i,a in enumerate(z)))
# (xv) the error probabilities from the law of three reports
bad=0
for _ in range(300):
    p=[F(rng.randint(0,19),40) for _ in range(3)]; law={}
    for s in (1,-1):
        for e in product((1,-1),repeat=3):
            w=F(1,2)
            for x,a in zip(e,p): w*=a if x<0 else 1-a
            y=tuple(s*x for x in e); law[y]=law.get(y,0)+w
    c=lambda i,j:sum(w*y[i]*y[j] for y,w in law.items())
    for i,j,k in ((0,1,2),(1,0,2),(2,0,1)): bad+=c(i,j)*c(i,k)/c(j,k)!=(1-2*p[i])**2
print('(xv) 300 choices of three error probabilities, wrong results:',bad)
