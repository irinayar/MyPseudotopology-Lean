# Exact checks for "S(n) >= n+5 if 4|n, n>=16": identities on laws, the two abstract pairs, elementary inequalities.
import io,contextlib
from fractions import Fraction as F
src=open("growth.py",encoding="utf-8").read(); src=src[:src.index("for nm,L in laws.items():")]
exec(src)
for nm in ("4","8","12","16"):
    L=merge(laws[nm]); n=len(L[0][0]); nu=F(n,4); lam=F(n,n-1); r=len(L); k=r-n+1
    P=[w for _,w in L]; X=[x for x,_ in L]; a=[(lam/p-n)/4 for p in P]
    t=[[F(-sum(u*v for u,v in zip(x,y)),4) for y in X] for x in X]
    for i in range(r):
        assert a[i]>=1
        assert sum(P[j]*t[i][j]*(t[i][j]-1) for j in range(r) if j!=i)==nu*(a[i]-1)*P[i]
    assert sum(1/(nu+x) for x in a)==4-1/nu and sum(x/(nu+x) for x in a)==k
    print("law",nm,"rows",r,"= n +",r-n,"identity ok, squared lengths",sorted({str(x) for x in a}))
for nu,cs in ((4,(1,1,1,2,4)),(6,(1,1,1,2,3))):
    rows=[(i,c) for i,c in enumerate(cs) for _ in range(1+nu//c)]
    assert sum(F(1,nu+c) for _,c in rows)==4-F(1,nu)
    print("abstract pair n",4*nu,"rows",len(rows),"= n +",len(rows)-4*nu,"block sizes",[1+nu//c for c in cs])
for m in range(25,2000):   # largest possible indices in the case of three classes
    X2=F((m+1)**2*(5*m-1),(m-1)**2); assert (X2+1)/m<6
print("index bound ok for mu = 25..1999")
