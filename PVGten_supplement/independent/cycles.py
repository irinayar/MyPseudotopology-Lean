# Laws on ten sites with 19 or 20 patterns and site symmetries of order 3 and 5 (PVG IX, Proposition 3.5).
# (a) Exact form of the double five-cycle search: for each set of four of the 50 orbits of size 5 of
#     g=(0 1 2 3 4)(5 6 7 8 9), the 45 pair equations  sum_o w_o c_o(i,j) = 2/9  have no solution, not even
#     with negative w.  Certificate: N = [c_o columns | 2], scaled by 9 on the left: the 45 x 5 integer matrix
#     [9 c | 2] has rank 5, shown by det(N^T N) != 0 in exact integer arithmetic.
# (b) One three-cycle: the bound 5/38 for the mass of an orbit of size 3, in exact arithmetic.
from itertools import combinations
from fractions import Fraction as F
BL=[frozenset(c) for c in combinations(range(10),5)]
PAIRS=list(combinations(range(10),2))
def orbits_of(g):
    seen=set(); out=[]
    for b in BL:
        if b in seen: continue
        o=[b]
        while g(o[-1])!=b: o.append(g(o[-1]))
        seen|=set(o); out.append(o)
    return out
g=lambda b: frozenset((i+1)%5 if i<5 else 5+(i-4)%5 for i in b)
orb=orbits_of(g); mov=[o for o in orb if len(o)==5]
C=[[9*sum(1 for b in o if i in b and j in b) for i,j in PAIRS] for o in mov]
def det(M):  # Bareiss, exact integers
    M=[r[:] for r in M]; n=len(M); s=1; prev=1
    for k in range(n-1):
        if M[k][k]==0:
            for r in range(k+1,n):
                if M[r][k]!=0: M[k],M[r]=M[r],M[k]; s=-s; break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n):
                M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k]
    return s*M[n-1][n-1]
dot=lambda u,v: sum(a*b for a,b in zip(u,v))
two=[2]*45
G=[[dot(C[a],C[b]) for b in range(50)] for a in range(50)]; Gt=[dot(C[a],two) for a in range(50)]
bad=0; n=0; rest=[]
for q in combinations(range(50),4):
    n+=1
    M=[[G[a][b] for b in q]+[Gt[a]] for a in q]+[[Gt[b] for b in q]+[dot(two,two)]]
    if det(M)==0: bad+=1; rest.append(q)
print('(a) orbits of size 5:',len(mov),' sets of four:',n,' sets with det(N^T N) = 0:',bad)
import sympy as sp
ranks={}; cons=0
for q in rest:
    M=sp.Matrix([[C[a][r] for a in q] for r in range(45)]); N=M.row_join(sp.Matrix(two))
    rm,rn=M.rank(),N.rank(); ranks[(rm,rn)]=ranks.get((rm,rn),0)+1; cons+=(rm==rn)
print('(a) for these sets: (rank of the pair columns, rank with the right side) ->',ranks,'; consistent systems:',cons)
# (b) one three-cycle on sites 0,1,2. A block meeting {0,1,2} in 1 or 2 sites; P = average over the cycle.
for k in (1,2):
    b=frozenset([0]+list(range(3,7))) if k==1 else frozenset([0,1]+list(range(3,6)))
    x=[1 if i in b else -1 for i in range(10)]
    m=F(sum(x[:3]),3); px=[m]*3+x[3:]
    v2=1+F(9,10)*sum(c*c for c in px)
    print('(b) block meeting the 3-cycle in',k,'site(s): |v|^2 =',v2,' orbit mass at most',1/v2)
print('(b) moving mass 5/6 needs at least',-(-F(5,6)//F(5,38)),'orbits of size 3')
