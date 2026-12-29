# numerical and exact checks of Propositions 2.1, 2.3, 3.1, 3.2 and 3.3
import itertools,math,random
from fractions import Fraction as F
random.seed(3); h=lambda p:0 if p in(0,1) else -p*math.log2(p)-(1-p)*math.log2(1-p); H=lambda d:-sum(float(v)*math.log2(v) for v in d if v>0)
# Prop 2.1: best product law, chain-forests; numeric minimisation over products on all antichains
def upsets(n,E): return [x for x in itertools.product((0,1),repeat=n) if all(x[u]<=x[v] for u,v in E)]
def r14(n,E):
    par={v:u for u,v in E}; r={v:random.uniform(.1,.9) for v in range(n)}   # r = P(1 | parent 0)
    rows=upsets(n,E); P={}
    for x in rows:
        p=1
        for v in range(n):
            if v in par and x[par[v]]: continue
            p*=r[v] if x[v] else 1-r[v]
        P[x]=p
    assert abs(sum(P.values())-1)<1e-12; best=0;bestF=None
    for f in itertools.product((0,1,2),repeat=n):   # 2 = free
        fr=[v for v in range(n) if f[v]==2]; ex=[tuple(dict(zip(fr,c)).get(v,f[v]) for v in range(n)) for c in itertools.product((0,1),repeat=len(fr))]
        if all(e in P for e in ex):
            m=sum(P[e] for e in ex)
            if m>best+1e-15: best=m;bestF=(f,ex)
            # conditional law is a product
            q=[sum(P[e] for e in ex if e[v])/m for v in range(n)]
            for e in ex: assert abs(P[e]/m-math.prod(q[v] if e[v] else 1-q[v] for v in fr))<1e-9
    # random products with finite divergence
    lo=9e9
    for _ in range(4000):
        f=random.choice(list(itertools.product((0,1,2),repeat=n))); fr=[v for v in range(n) if f[v]==2]; q=[random.random() for _ in range(n)]
        ex=[tuple(dict(zip(fr,c)).get(v,f[v]) for v in range(n)) for c in itertools.product((0,1),repeat=len(fr))]
        if all(e in P for e in ex):
            D=sum((w:=math.prod(q[v] if e[v] else 1-q[v] for v in fr))*math.log2(w/P[e]) for e in ex); lo=min(lo,D); assert D>=-math.log2(best)-1e-9
    return -math.log2(best),lo
for n,E in ((2,[(0,1)]),(3,[(0,1),(0,2)]),(3,[(0,1),(1,2)]),(4,[(0,1),(0,2),(3,2+0)][:2]),(4,[(0,1),(1,2),(1,3)]),(5,[(0,1),(0,2),(3,4)])): print("Prop 2.1",n,E,r14(n,E))
# Prop 2.3
w=0
for _ in range(200000):
    n=random.randint(2,6); s=random.choice((.5,.1,.01)); p=sorted(min(1,max(0,.5+s*random.uniform(-1,1))) for _ in range(n)); g=[b-a for a,b in zip([0]+p,p+[1])]; loss=sum(map(h,p))-H(g); e=n-1-loss; assert e>-1e-9
    l=sum((x-.5)**2 for x in p); r=n*e*math.log(2)/(2*(n-1)); assert l<=r+1e-9; w=max(w,l/r if r>1e-9 else 0)
print("Prop 2.3 worst ratio",w)
# Prop 3.1 theta graph, paths with two or one edges
for L in ((1,2,2),(2,2,2),(1,2,3)):
    V=2; E=[]
    for l in L:
        a=0
        for k in range(l-1): E.append((a,V)); a=V; V+=1
        E.append((a,1))
    a=[F(random.randint(1,9),10) for _ in E]; P={}
    for y in itertools.product((1,-1),repeat=len(E)):
        s=F(0)
        for x in itertools.product((1,-1),repeat=V): s+=math.prod((1+a[i]*y[i]*x[u]*x[v])/2 for i,(u,v) in enumerate(E))
        P[y]=s/2**V
    chi=sum(v*v for v in P.values())*2**len(E)-1; r=[];k=0; ix=[]
    for l in L: r.append(math.prod(a[k:k+l])); ix.append(range(k,k+l)); k+=l
    A=lambda y,i:math.prod(y[j] for j in ix[i]); c1=lambda y:A(y,0)*A(y,1); c2=lambda y:A(y,0)*A(y,2); m=lambda f:sum(P[y]*f(y) for y in P)
    assert chi==(r[0]*r[1])**2+(r[0]*r[2])**2+(r[1]*r[2])**2 and m(lambda y:c1(y)*c2(y))-m(c1)*m(c2)==r[1]*r[2]*(1-r[0]**2)
print("Prop 3.1 ok")
# Prop 3.2 grid: u,v,w in sixths
def comp(u,v,w):
    p=sum(z>0 for z in(u,v,w))
    return (u*v<=w and u*w<=v and v*w<=u) if p==3 else p<=1
for u,v,w in itertools.product([F(i,6) for i in range(7)],repeat=3):
    ok=False
    if u*v*w>0: t=[float(u*v/w),float(u*w/v),float(v*w/u)]; ok=max(t)<=1+1e-12
    else: ok=sum(z>0 for z in(u,v,w))<=1
    assert ok==comp(u,v,w)
# Prop 3.3
for r,op in ((F(0),lambda q:F(1,2)),(F(1,2),lambda q:F(1)/(2*(1+F(1,2)*q)))):
    print("Prop 3.3",r,sorted({(1+r*math.prod(y))/8*op(math.prod(y)) for y in itertools.product((1,-1),repeat=3)}))
