# usage: check_cert.py : integers only.  For each of the structures on 18 sites: row sums, Q>=0 on the sum-zero space (exact
# elimination in fractions), and the certificates of cone.py against all 24310 pairs of balanced vectors.
import json,glob,itertools,time,sys,numpy as np
from fractions import Fraction as F
n=18; t0=time.time(); pt,pts=int(sys.argv[1]),int(sys.argv[2])
X=[]
for c in itertools.combinations(range(1,n),n//2-1):
    x=-np.ones(n,np.int64); x[0]=1; x[list(c)]=1; X.append(x)
X=np.array(X); assert len(X)==24310 and (X.sum(1)==0).all()
cert={};rest=[]
for f in glob.glob("cone_18_*.json"):
    j=json.load(open(f)); cert.update(j["cert"]); rest+=j["rest"]
def dec(k):
    P=[];Z=[]
    for i in range(24):
        if not k[i]: break
        P.append(int(k[i])>>5&1); Z.append(int(k[i])&31)
    K=len(P);R=[[0]*K for _ in range(K)];b=0
    for i in range(K):
        for j in range(i): R[i][j]=R[j][i]=int(k[24+(b>>3)])>>(b&7)&1; b+=1
    return P,Z,R
def pos(Q4):   # exact rank and positivity, integer matrix, Gaussian elimination in fractions
    A=[[F(int(v)) for v in r] for r in Q4]; rk=0
    for i in range(n):
        p=A[i][i]
        if p<0: return None
        if p==0:
            if any(A[i][j]!=0 for j in range(i,n)): return None
            continue
        rk+=1
        for a in range(i+1,n):
            if A[a][i]!=0:
                f=A[a][i]/p
                for b in range(i,n): A[a][b]-=f*A[i][b]
    return rk
seen=out=0; ranks={}; blocks=[]
allk=[(d,i,k) for d in (1,3,5,7,9) for i,k in enumerate(np.load(f"full_18_{d}.npy"))]
for d,i,k in allk[pt::pts]:
    P,Z,R=dec(k); a=9+d; assert sum(Z)==n and sum(z for p,z in zip(P,Z) if p==0)==a
    own=[b for b in range(len(P)) for _ in range(Z[b])]
    # 4Q in integers, epsilon=1/4: diagonal 27; same block 21; same part 5 or -11; different parts -3 or 13
    Q4=np.array([[27 if u==v else 21 if own[u]==own[v] else ((-11 if R[own[u]][own[v]] else 5) if P[own[u]]==P[own[v]] else (13 if R[own[u]][own[v]] else -3)) for v in range(n)] for u in range(n)],np.int64)
    assert (Q4.sum(1)==0).all(); r=pos(Q4); assert r is not None; ranks[r]=ranks.get(r,0)+1; seen+=1
    key=f"{d},{i}"
    if key in cert:
        D_,Y=cert[key]; K=len(P); B=np.zeros((K,K),np.int64); it=iter(Y)
        for p in range(K):
            for q in range(p,K): B[p,q]=B[q,p]=next(it)
        W=B[np.ix_(own,own)]; mx=int(np.einsum('ij,jk,ik->i',X,W,X).max()); val=int((W*Q4).sum())   # 4<W,Q>
        # sum q_x x^T W x <= mx * sum q_x = mx*27/4, so 4<W,Q> <= 27*mx is necessary
        assert val>27*mx,(key,val,mx); out+=1
    else: blocks.append(key)
print("structures",seen,"excluded in integers",out,"left",len(blocks),"ranks",ranks,round(time.time()-t0,1),"s")
