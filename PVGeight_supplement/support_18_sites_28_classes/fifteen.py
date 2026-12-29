# Independent exact check of the fifteen exclusions among the 657 structures for 28 classes on 18 sites.
# usage: python -I fifteen.py structures_18.json dual.json
import json,sys,math
from fractions import Fraction as F
from itertools import combinations
import numpy as np
S=json.load(open(sys.argv[1])); D=json.load(open(sys.argv[2]))
idx=np.array(list(combinations(range(18),9))); X=-np.ones((len(idx),18),dtype=np.int64)
np.put_along_axis(X,idx,1,axis=1); assert len(X)==48620 and not X.sum(1).any()
def inverse(M):
    n=len(M); A=[[F(int(v)) for v in r]+[F(i==j) for j in range(n)] for i,r in enumerate(M)]
    piv=[]
    for c in range(n):
        assert A[c][c]>0                 # no exchange: all pivots positive, so M is positive definite
        piv.append(A[c][c]); r=[v/A[c][c] for v in A[c]]; A[c]=r
        for i in range(n):
            if i!=c and A[i][c]: f=A[i][c]; A[i]=[a-f*b for a,b in zip(A[i],r)]
    return [r[n:] for r in A]
low=None
for num,(d,p,z,E),u,v in D:
    assert S[num][:4]==[d,p,z,E]
    blk=[i for i,k in enumerate(z) for _ in range(k)]; n=18; assert len(blk)==n
    c=[1 if p[b]=='A' else -1 for b in blk]; assert sum(c)==2*d
    e={tuple(t) for t in E}|{tuple(t[::-1]) for t in E}
    T=np.zeros((n,n),dtype=np.int64)
    for i in range(n):
        for j in range(n):
            if i!=j: T[i,j]=1 if blk[i]==blk[j] else (-c[i]*c[j] if (blk[i],blk[j]) in e else 0)
    cc=np.outer(c,c); C=28*np.eye(n,dtype=np.int64)-1+cc+4*T
    Q4=22*np.eye(n,dtype=np.int64)+1+4*cc+16*T          # 4Q
    assert not C.sum(0).any() and not Q4.sum(0).any() and (np.diag(C)==28).all() and (np.diag(Q4)==27).all()
    I=inverse(Q4+1); L=math.lcm(*(t.denominator for r in I for t in r))   # 4M=4Q+J, h=4 x^T(4M)^{-1}x
    B=np.array([[int(4*t*L) for t in r] for r in I],dtype=object); assert max(abs(int(t)) for t in B.ravel())*324<2**62
    h=((X@B.astype(np.int64))*X).sum(1)
    b=np.stack([X[:,[i for i in range(n) if blk[i]==k]].sum(1) for k in range(len(z))],1)
    P=[(i,j) for i in range(len(z)-1) for j in range(i,len(z)-1)]; assert len(u)==len(v)==len(P)+1
    def val(w): return w[0]+sum(a*b[:,i]*b[:,j] for a,(i,j) in zip(w[1:],P))
    def tot(w,M,t):
        o=lambda i,j:int(M[np.ix_([a for a in range(n) if blk[a]==i],[a for a in range(n) if blk[a]==j])].sum())
        return w[0]*t+sum(a*o(i,j) for a,(i,j) in zip(w[1:],P))
    U=val(u); V=val(v); assert V.min()>=0
    assert all(int(a)*L+int(k)*int(w)>=0 for a,k,w in zip(U,h,V))
    t=tot(u,Q4,27)+tot(v,4*C,112); assert t<0
    low=max(low,t) if low is not None else t
    print(num,"d =",d,"sum",t,"smallest h",min(h)/L)
print("excluded",len(D),"largest sum",low)
