"numerical checks of the propositions on pins and on noisy reports (small random examples, exhaustive)"
import itertools,random,math
from collections import Counter,defaultdict
random.seed(3); H=lambda D:-sum(p*math.log2(p) for p in D.values() if p>0); h=lambda p:0 if p in(0,1) else -p*math.log2(p)-(1-p)*math.log2(1-p)
def comps(n,E):
    c=list(range(n))
    for u,v in E:
        a,b=c[u],c[v]; c=[a if x==b else x for x in c]
    return c
def rnd(m):
    w=[random.random()**3 for _ in range(1<<m)]; s=sum(w); return [x/s for x in w]           # any dependence
bad=0
for _ in range(150):                      # greedy pins, and residual entropy by brute force
    n=random.randint(3,5); E=[e for e in itertools.combinations(range(n),2) if random.random()<.6]; m=min(len(E),5); E=E[:m]; w=rnd(m)
    C=[comps(n,[E[i] for i in range(m) if k>>i&1]) for k in range(1<<m)]; f=lambda U:sum(p*len({c[u] for u in U}) for p,c in zip(w,C))
    U=random.sample(range(n),2); T=0
    for p,k in zip(w,range(1<<m)):
        J=defaultdict(Counter)
        for x in itertools.product((0,1),repeat=n): J[tuple(x[E[i][0]]^x[E[i][1]] for i in range(m) if k>>i&1),tuple(x[u] for u in U)][x]+=2.**-n
        T+=p*sum(sum(c.values())*H({a:b/sum(c.values()) for a,b in c.items()}) for c in J.values())
    exp=sum(p*len(set(c)) for p,c in zip(w,C)); bad+=abs(T-(exp-f(U)))>1e-9
    for k in range(1,n+1):
        G=[]
        for _ in range(k): G.append(max((v for v in range(n) if v not in G),key=lambda v:f(G+[v])))
        bad+=f(G)<(1-(1-1/k)**k)*max(f(V) for V in itertools.combinations(range(n),k))-1e-12
    if m: # tree bound: failures of m edges with these joint probabilities
        q=sorted((sum(p for k,p in enumerate(w) if not k>>i&1) for i in range(m)),reverse=True); val=sum(p*2.**-(m-bin(k).count('1')) for k,p in enumerate(w)); B=1-sum(2.**-(i+1)*x for i,x in enumerate(q)); bad+=val>B+1e-12
        cuts=[1]+q+[0]; bad+=abs(sum((cuts[i]-cuts[i+1])*2.**-i for i in range(m+1))-B)>1e-12
for _ in range(100):                      # two noisy pins
    p,q=sorted((random.random()/2,random.random()/2)); J=defaultdict(dict)
    for r,a,b in itertools.product((0,1),repeat=3): J[a,b][r]=.5*(p if a!=r else 1-p)*(q if b!=r else 1-q)
    R=sum(sum(c.values())*H({r:x/sum(c.values()) for r,x in c.items()}) for c in J.values()); bad+=abs(R-(h(p)+h(q)-h(p+q-2*p*q)))>1e-9; bad+=abs(sum(min(c.values()) for c in J.values())-p)>1e-12
par=lambda x:bin(x).count('1')&1
for _ in range(150):                      # reports with errors of any joint law
    n=random.randint(2,4); E=[e for e in itertools.combinations(range(n),2) if random.random()<.6]; r=random.randint(1,4); A=[random.randrange(1<<n) for _ in range(r)]; w=rnd(r)
    D=lambda x:tuple((x>>u^x>>v)&1 for u,v in E); im=lambda x:sum(par(a&x)<<i for i,a in enumerate(A)); I={im(x) for x in range(1<<n)}; K=[x for x in range(1<<n) if not any(D(x))]
    J=Counter(); Y=Counter(); Z=Counter()
    for x in range(1<<n):
        for e,p in enumerate(w): J[im(x)^e,D(x)]+=p/2**n; Y[im(x)^e]+=p/2**n; Z[D(x)]+=p/2**n/1
    Q=Counter(); V=Counter()
    for e,p in enumerate(w):
        Q[min(e^i for i in I)]+=p
        for u in K: V[e^im(u)]+=p/len(K)
    bad+=abs(H(Y)+H(Z)-H(J)-(math.log2(len(I))+H(Q)-H(V)))>1e-9
print('violations',bad)
