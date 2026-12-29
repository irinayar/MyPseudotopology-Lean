"""checks of the statements on dependent missing edges, extra pins, dependent errors of two pins, and on the weights of a law"""
import itertools,math,os,random,sys
from fractions import Fraction as F
from collections import defaultdict
random.seed(30); h=lambda D:-sum(float(p)*math.log2(p) for p in D if p>0)
# 1. smallest success probability in a tree with one pin: linear program over all joint laws of the missing edges
import numpy as np
from scipy.optimize import linprog
bad=0
for _ in range(200):
    m=random.randint(1,6); p=sorted((random.random() for _ in range(m)),reverse=True); O=list(itertools.product((0,1),repeat=m)); A=[[1]*len(O)]+[[o[i] for o in O] for i in range(m)]; c=[2.0**-sum(o) for o in O]
    lo=linprog(c,A_eq=A,b_eq=[1]+p,method='highs').fun; r=linprog([-x for x in c],A_eq=A,b_eq=[1]+p,method='highs'); hi=-r.fun
    s=sum(p); k=math.floor(s); bad+=abs(lo-2.0**-k*(1-(s-k)/2))>1e-8 or abs(hi-(1-sum(x/2**(i+1) for i,x in enumerate(p))))>1e-8
    q=p+[0]; w=dict(zip(O,r.x)); bad+=any(abs(w[tuple([1]*j+[0]*(m-j))]-((q[j-1] if j else 1)-q[j]))>1e-7 for j in range(m+1))     # the largest value has only one law
print('smallest and largest success, 200 trees, violations',bad)
# 2. extra pins after the losses: expected entropy left = sum_{j>k} P(K>=j)
bad=0
for _ in range(100):
    m=random.randint(1,5); w=[random.randint(0,9) for _ in range(1<<m)]; w[0]+=1; T=sum(w); K=[bin(a).count('1') for a in range(1<<m)]
    for k in range(m+1): bad+=sum(F(x,T)*max(a-k,0) for x,a in zip(w,K))!=sum(F(sum(x for x,a in zip(w,K) if a>=j),T) for j in range(k+1,m+1))
print('extra pins, violations',bad)
# 3. two pins with dependent errors
bad=0
for _ in range(500):
    w=[random.randint(0,20) for _ in range(4)]; T=sum(w) or 1; q={(a,b):F(w[2*a+b],T) for a in(0,1) for b in(0,1)}
    if sum(w)==0: continue
    p1=q[1,0]+q[1,1]; p2=q[0,1]+q[1,1]
    if not p1<=p2<=F(1,2): continue
    J=defaultdict(F)
    for (a,b),v in q.items():
        for r in (0,1): J[r,r^a,r^b]+=v/2
    err=1-sum(max(J[0,a,b],J[1,a,b]) for a in(0,1) for b in(0,1)); d=q[0,1]+q[1,0]; left=h(J.values())-h([J[0,a,b]+J[1,a,b] for a in(0,1) for b in(0,1)])
    bad+=err!=p1 or abs(left-h(q.values())+h([d,1-d]))>1e-9
print('dependent errors of two pins, violations',bad)
# 4. eigenvalues and weights on the known laws
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','PVGeight_supplement','constructions'))
from oddpairs import odd
for m in (3,5,7,9):
    law,_=odd(m); n=2*m; cl=defaultdict(F)
    for x,p in law: x=tuple(int(a) for a in x); cl[x if x[0]>0 else tuple(-a for a in x)]+=p
    X=np.array(list(cl)); w=np.array([float(v) for v in cl.values()]); C=X.T@X; B=np.linalg.svd(np.ones((1,n)))[2][1:].T; e=np.linalg.eigvalsh(B.T@C@B); bad=0
    for th in np.linspace(.5*e.min(),1.5*e.max(),997): bad+=(w<n/((n-1)*th)-1e-12).sum()<(e>th+1e-9).sum() or (w>n/((n-1)*th)+1e-12).sum()<(e<th-1e-9).sum()
    print(n,'sites, eigenvalues and weights, violations',int(bad))
