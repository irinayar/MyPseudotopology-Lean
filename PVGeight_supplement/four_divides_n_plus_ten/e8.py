# dominant w in E8 with <w,w>=r*m ; V={roots v:<w,v>=r}; which w lie in cone of V?
from fractions import Fraction as F
from itertools import combinations,product
import pickle
# roots, coordinates doubled
R=[]
for i,j in combinations(range(8),2):
    for a in(2,-2):
        for b in(2,-2):
            v=[0]*8; v[i]=a; v[j]=b; R.append(tuple(v))
for s in product((1,-1),repeat=8):
    if s.count(-1)%2==0: R.append(s)
assert len(R)==240
ip=lambda a,b: sum(x*y for x,y in zip(a,b))
simple=[(1,-1,-1,-1,-1,-1,-1,1),(2,2,0,0,0,0,0,0)]+[tuple(-2 if k==i else 2 if k==i+1 else 0 for k in range(8)) for i in range(6)]
G=[[ip(a,b)//4 for b in simple] for a in simple]
M=[[F(x) for x in g]+[F(i==j) for j in range(8)] for i,g in enumerate(G)]
for i in range(8):
    p=M[i][i]; M[i]=[x/p for x in M[i]]
    for j in range(8):
        if j!=i: f=M[j][i]; M[j]=[a-f*b for a,b in zip(M[j],M[i])]
Q=[[int(x) for x in row[8:]] for row in M]  # inverse Cartan = Gram of fundamental weights
om=[tuple(sum(Q[i][k]*simple[k][c] for k in range(8)) for c in range(8)) for i in range(8)]
def dom(N):
    out=[]
    def rec(i,co,lin,q):
        # q=current norm, lin[j]=<cur,om_j>
        if i==8:
            if q==N: out.append(tuple(co))
            return
        n=0
        while True:
            qq=q+2*n*lin[i]+n*n*Q[i][i]
            if qq>N: break
            rec(i+1,co+[n],[l+n*Q[i][j] for j,l in enumerate(lin)],qq); n+=1
    rec(0,[],[0]*8,0); return out
def vec(co): return tuple(sum(c*o[k] for c,o in zip(co,om)) for k in range(8))
