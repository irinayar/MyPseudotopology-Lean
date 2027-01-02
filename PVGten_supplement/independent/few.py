# Laws on ten sites with few patterns: exact checks of ChatGPT Hourly020318 R10, R11, R13, R14.
# A law: probabilities on the 252 five-subsets of {0..9}, each site in the block with prob 1/2,
# each pair with prob 2/9.
from itertools import combinations
from fractions import Fraction as F
import numpy as np, sympy as sp
BL=[frozenset(c) for c in combinations(range(10),5)]
PAIRS=list(combinations(range(10),2))
def islaw(W):
    assert all(x>=0 for x in W.values()) and sum(W.values())==1
    assert all(sum(x for b,x in W.items() if i in b)==F(1,2) for i in range(10))
    assert all(sum(x for b,x in W.items() if i in b and j in b)==F(2,9) for i,j in PAIRS)
    return True
def layered(B,probs):
    # probability probs[t] spread uniformly over the blocks meeting B in t sites
    W={}
    for t,p in enumerate(probs):
        L=[b for b in BL if len(b&B)==t]
        for b in L: W[b]=F(p)/len(L)
    return {b:x for b,x in W.items() if x}
# R14: one block with probability 2/27 = 4/54, none on its complement
B=frozenset(range(5))
W=layered(B,[0,0,F(35,54),F(15,54),0,F(4,54)])
print('R14: law',islaw(W),'; P(B) =',W[B],'; P(complement of B) =',W.get(frozenset(range(5,10)),0))
# R13: triple envelope; for u in {0,1/12,1/6} put P(K=j) on the blocks meeting T in j sites, uniformly
T=frozenset(range(3))
for u in (F(0),F(1,12),F(1,6)):
    W=layered(T,[F(1,6)-u,F(1,6)+3*u,F(2,3)-3*u,u])
    print('R13: u =',u,' law',islaw(W))
# R10: the double five-cycle g=(0 1 2 3 4)(5 6 7 8 9); supports of size 20 stable under g
g=lambda b: frozenset((i+1)%5 if i<5 else 5+(i-4)%5 for i in b)
orbits=[];seen=set()
for b in BL:
    if b in seen: continue
    o=[b]
    while g(o[-1])!=b: o.append(g(o[-1]))
    seen|=set(o); orbits.append(o)
fixed=[o for o in orbits if len(o)==1]; moving=[o for o in orbits if len(o)==5]
print('R10: orbits',len(orbits),' fixed blocks',len(fixed),' moving orbits',len(moving))
C=np.array([[sum(1 for b in o if i in b and j in b) for i,j in PAIRS] for o in moving],dtype=float)  # 50 x 45
tgt=np.full(45,2/9)
good=0; cand=0
for q in combinations(range(50),4):
    M=C[list(q)].T
    w,res,rk,_=np.linalg.lstsq(M,tgt,rcond=None)
    if np.abs(M@w-tgt).max()<1e-9:
        cand+=1
        Ms=sp.Matrix([[sp.Integer(int(round(v))) for v in row] for row in M]); ts=sp.Matrix([sp.Rational(2,9)]*45)
        sol=sp.linsolve((Ms,ts))
        for s in sol:
            if all(sp.nsimplify(x).is_positive for x in s): good+=1
print('R10: quadruples',sum(1 for _ in combinations(range(50),4)),' with a solution',cand,' with a positive solution',good)
