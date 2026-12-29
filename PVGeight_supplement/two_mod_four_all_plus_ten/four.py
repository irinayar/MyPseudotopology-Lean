# the four rejected structures with n>=46: small integer vectors, checked with the full n x n matrix Q
from fractions import Fraction as F
import numpy as np, itertools
L=[(54,3,5,[15,3,3,6,6,6,6,9],[3,3,5,5,7]),(102,3,7,[15,15,15,6,6,6,6,6,6,21],[3,3,5,5,6,6,7]),(46,7,7,[5,4,4,2,4,2,2,2,2,4,2,4,4,5],[15,51,61,85,91,103,126]),(54,8,8,[6]+[3]*14+[6],[31,103,121,171,181,205,211,254])]
def full(n,p,z,cd,x):
    e=F(4,n-2);k=6-2*e; blk=[i for i,s in enumerate(z) for _ in range(s)]; q=len(z)-p
    edge=lambda i,j:(1 if i==j else 0) if (i<p)==(j<p) else int(1-2*((cd[max(i,j)-p]>>min(i,j))&1)==1)
    v=[x[b] for b in blk]; c=[1 if b<p else -1 for b in blk]; t=F(0)
    deg=[sum(edge(blk[a],blk[b]) for b in range(n) if b!=a) for a in range(n)]; a0=sum(z[:p]); b0=n-a0
    assert all(deg[i]==((b0-5)//2 if c[i]==1 else (a0-5)//2) for i in range(n))
    for a in range(n):
        for b in range(n): t+=v[a]*v[b]*(k*(a==b)-(1-e)+c[a]*c[b]+4*(a!=b and edge(blk[a],blk[b])))
    return t
rng=np.random.default_rng(0)
for n,p,_,z,cd in L:
    m=len(z); print("n",n,"A",z[:p],"B",z[p:],"a,b",sum(z[:p]),sum(z[p:]))
    for i in range(p): print("   A%d (size %d) joined to B:"%(i+1,z[i]),[j+1 for j in range(m-p) if not (cd[j]>>i)&1])
    M=np.zeros((m,m)); M[np.arange(m),np.arange(m)]=2
    for i in range(p):
        for j in range(m-p): M[i,p+j]=M[p+j,i]=1-2*((cd[j]>>i)&1)
    Z=np.array(z,float); e=4/(n-2); W=np.outer(Z,Z)*(2*M+e)+np.diag((2-2*e)*Z); w,V=np.linalg.eigh(np.outer(Z**-.5,Z**-.5)*W)
    print("   least eigenvalues",w[:3].round(3)); v=V[:,0]/np.sqrt(Z); best=None
    for sc in np.arange(1,6.01,.05):
        x=np.rint(v/abs(v).max()*sc).astype(int)
        if x@W@x<-1e-9: best=x; break
    print("   v",best.tolist(),"v^TQv =",full(n,p,z,cd,best.tolist()),flush=True)
print("--- more symmetric vectors")
for i,x in ((0,[0,1,-1,1,1,-1,-1,0]),(2,None),(3,None)):
    n,p,_,z,cd=L[i]
    if x: print(n,x,full(n,p,z,cd,x)); continue
    m=len(z); best=[]
    if i==2:
        for x in itertools.product((-1,0,1),repeat=m):
            if sum(map(abs,x))>7 or next((t for t in x if t),1)<0: continue
            Z=z; e=4/(n-2); sv=sum(a*b for a,b in zip(Z,x)); 
            M=[[0]*m for _ in range(m)]
            val=(2-2*e)*sum(a*b*b for a,b in zip(Z,x))+e*sv*sv+4*sum((Z[k]*x[k])**2 for k in range(m))+4*sum((1-2*((cd[j]>>a)&1))*Z[a]*x[a]*Z[p+j]*x[p+j] for a in range(p) for j in range(m-p) if x[a] and x[p+j])
            if val<0: best.append((sum(map(abs,x)),val,x))
        best.sort(); print(n,len(best),best[:4]); print(full(n,p,z,cd,list(best[0][2])))
