# ChatGPT Hourly020318 R11: the smallest face containing the 23- and 21-pattern laws of PVGten Theorem 3.1.
from itertools import combinations
from fractions import Fraction as F
import sympy as sp
BL=[frozenset(c) for c in combinations(range(10),5)]
PAIRS=list(combinations(range(10),2))
R07={2:3,6:3,45:3,52:3,70:3,76:1,85:2,99:2,103:2,104:2,111:3,147:2,154:2,155:2,168:2,169:2,172:2,173:2,175:1,198:3,200:3,230:3,248:3}
R09={6:3,21:3,52:3,53:3,70:3,76:4,85:2,99:2,103:2,104:2,140:3,149:2,153:2,154:2,167:2,168:2,172:2,200:3,206:3,248:3,249:3}
U=sorted(set(R07)|set(R09))
A=sp.Matrix([[1 if (i in BL[k] and j in BL[k]) else 0 for k in U] for i,j in PAIRS])
r=A.rank(); print('union',len(U),' rank',r,' face dimension',len(U)-r)
t=sp.Matrix([sp.Rational(2,9)]*45)
# vertices of {w>=0 on U : A w = t}: for each choice of len(U)-r coordinates set to zero, solve
V=set()
for Z in combinations(range(len(U)),len(U)-r):
    keep=[k for k in range(len(U)) if k not in Z]
    sub=A[:,keep]
    if sub.rank()<len(keep): continue
    sol=list(sp.linsolve((sub,t)))
    if not sol: continue
    w=[0]*len(U)
    for k,x in zip(keep,sol[0]): w[k]=x
    if all(x>=0 for x in w): V.add(tuple(w))
print('vertices',len(V))
for w in sorted(V,key=lambda w: sum(1 for x in w if x)):
    d={U[k]:w[k] for k in range(len(U)) if w[k]}
    den=sp.ilcm(*[sp.Rational(x).q for x in d.values()])
    tag='R07' if d=={k:sp.Rational(v,54) for k,v in R07.items()} else 'R09' if d=={k:sp.Rational(v,54) for k,v in R09.items()} else ''
    print(' patterns',len(d),' least common denominator',den,tag, ' support',sorted(d) if not tag else '')
    print('   numerators',[int(d[k]*den) for k in sorted(d)])
mid={k:(F(R07.get(k,0),54)+F(R09.get(k,0),54))/2 for k in U}
print('midpoint positive on all of the union:',all(x>0 for x in mid.values()))
