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
