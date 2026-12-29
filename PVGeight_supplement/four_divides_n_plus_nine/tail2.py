# the eight graphs A with at least 18 blocks in all, singular systems included.  (Adj-I)m=(1+t)1 on A.  If it is solvable, the sum of m is the same for all
# solutions: the matrix is symmetric, so for two solutions m,m' we have 1'm = m'(Adj-I)m/(1+t) = 1'm'.
import sys; sys.path.insert(0,"."); from fractions import Fraction as F
from siz import solve
L=[eval(l) for l in open("GE5.txt") if l.strip()]; worst=0
for c,adj in [z for z in L if len(z[0])==18]:
    a=sum(1 for x in c if x>0); D=[[(adj[i]>>j&1)-(i==j) for j in range(a)] for i in range(a)]; R,p=solve([r+[-1] for r in D])
    assert a not in p
    m=[F(0)]*a
    for r,q in zip(R,p): m[q]=-F(r[a])                       # free unknowns 0
    assert all(sum(x*y for x,y in zip(r,m))==1 for r in D)   # an exact solution
    s=sum(m); assert s>2; b=a+3*s-8; worst=max(worst,b); print("A with",a,"blocks, free",a-len(p),", sum",s,", at most",b,"blocks in all")
print("largest number of blocks",worst); assert worst<18
