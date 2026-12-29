# usage: verify_18.py part parts.  Reads only structures_18.json.  Every line is [d, parts of the blocks, sizes, joined pairs, Y]:
# joined blocks have S=-1 (same part) or S=1 (different parts); Y = upper triangle of the test matrix on blocks, or 0.
# Checks in integers and fractions: row sums of S, C and Q; Q>=0; the violated inequality (Y,Q) > (27/4) max x^T Y x.
import json,itertools,sys,time,collections,numpy as np
from fractions import Fraction as F
n=18; t0=time.time(); pt,pts=int(sys.argv[1]),int(sys.argv[2]); J=json.load(open("structures_18.json"))
X=np.array([[1 if (i==0 or i in c) else -1 for i in range(n)] for c in itertools.combinations(range(1,n),8)],np.int64); assert X.shape==(24310,18)
def rank_psd(A):
    A=[[F(int(v)) for v in r] for r in A]; rk=0
    for i in range(n):
        p=A[i][i]; assert p>=0
        if p==0: assert not any(A[i][i:]); continue
        rk+=1
        for a in range(i+1,n):
            f=A[a][i]/p
            if f: A[a]=[x-f*y for x,y in zip(A[a],A[i])]
    return rk
cnt=collections.Counter()
for d,P,Z,E,Y in J[pt::pts]:
    own=[b for b in range(len(Z)) for _ in range(Z[b])]; c=np.array([1 if P[b]=="A" else -1 for b in own]); assert len(own)==n and c.sum()==2*d
    E={tuple(e) for e in E}; S=np.zeros((n,n),np.int64)
    for u in range(n):
        for v in range(n):
            a,b=sorted((own[u],own[v]))
            if u!=v: S[u,v]=1 if a==b else ((-1 if P[a]==P[b] else 1) if (a,b) in E else 0)
    assert (2*S.sum(1)==-(5+d*c)).all(); I=np.eye(n,dtype=np.int64); O=np.ones((n,n),np.int64)
    C=28*I-O+np.outer(c,c)+4*S; Q4=22*I+O+4*np.outer(c,c)+16*S; assert not C.sum(1).any() and not Q4.sum(1).any()
    assert (Q4==4*C-90*I+5*O).all(); cnt["rank",rank_psd(Q4)]+=1
    if Y==0: cnt["left",d]+=1; continue
    K=len(Z); B=np.zeros((K,K),np.int64); B[np.triu_indices(K)]=Y; B=np.triu(B)+np.triu(B,1).T; W=B[np.ix_(own,own)]
    assert int((W*Q4).sum())>27*int(((X@W)*X).sum(1).max()); cnt["excluded",d]+=1
print(sorted(cnt.items(),key=str),round(time.time()-t0,1),"s")
