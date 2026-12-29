# usage: lp.py n part parts limit : for each structure, LP over all balanced sign vectors (grouped by block counts)
import sys,glob,time,itertools,math,numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,vstack,hstack,identity
n,pt,pts,TL=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]); t0=time.time()
e=4/(n-2); M=(n-2)/((n-1)*(n+2)); KM=26
items=[]
for d in range(1,n//2+1,2):
    F=np.load(f"full_{n}_{d}.npy"); items+=[(d,i,F[i]) for i in range(len(F))]
def dec(k):
    P=[];Z=[]
    for i in range(KM-2):
        if not k[i]: break
        P.append(int(k[i]>>5&1)); Z.append(int(k[i]&31))
    K=len(P);R=np.zeros((K,K),int);b=0
    for i in range(K):
        for j in range(i): R[i,j]=R[j,i]=k[KM-2+(b>>3)]>>(b&7)&1; b+=1
    return P,Z,R
def mats(P,Z,R):
    own=[i for i in range(len(P)) for _ in range(Z[i])]; Q=np.zeros((n,n))
    for u in range(n):
        for v in range(n):
            i,j=own[u],own[v]
            if u==v: Q[u,v]=7-e
            elif i==j: Q[u,v]=5+e
            else: Q[u,v]=(1+e-4*R[i,j]) if P[i]==P[j] else (-1+e+4*R[i,j])
    return own,Q
def cols(Z):
    # counts of + in each block, total n/2, up to complement
    X=np.zeros((1,0),int); s=np.zeros(1,int)
    for t,z in enumerate(Z):
        c=np.arange(z+1); X=np.concatenate([np.repeat(X,z+1,0),np.tile(c,len(X))[:,None]],1); s=X.sum(1); X=X[(s<=n//2)&(s+sum(Z[t+1:])>=n//2)]
    Zc=np.array(Z)-X; key=[(tuple(a)<=tuple(b)) for a,b in zip(X.tolist(),Zc.tolist())]; return X[key]
def solve(P,Z,R):
    own,Q=mats(P,Z,R); assert abs(Q.sum(1)).max()<1e-9 and np.linalg.eigvalsh(Q)[0]>-1e-6
    K=len(P); X=cols(Z); z=np.array(Z); m=2*X-z
    B=np.zeros((K,K))
    st=np.cumsum([0]+Z)[:-1]
    # quadratic form on block sums: G = sum over sites; use pseudo-inverse on the full matrix
    w,V=np.linalg.eigh(Q); pos=w>1e-7; Pi=(V[:,pos]/w[pos])@V[:,pos].T; Nu=V[:,~pos]@V[:,~pos].T
    full=np.array([[1.0 if u-st[own[u]]<x[own[u]] else -1.0 for u in range(n)] for x in X])
    h=np.einsum('ij,jk,ik->i',full,Pi,full); nu=np.einsum('ij,jk,ik->i',full,Nu,full)
    ok=nu<1e-6
    iu=[(i,j) for i in range(K) for j in range(i,K)]
    A=np.array([(m[:,i]*m[:,j]) for i,j in iu],float); S=np.zeros((K,n)); S[own,np.arange(n)]=1
    BQ=S@Q@S.T; C=Q+(n/(n-1)*np.eye(n)-np.ones((n,n))/(n-1))/M; BC=S@C@S.T
    qb=np.array([BQ[i,j] for i,j in iu]); cb=np.array([BC[i,j] for i,j in iu])
    size=np.array([math.prod(math.comb(int(zz),int(x)) for zz,x in zip(Z,r)) for r in X.tolist()],float)
    self=(m==0).all(1); size[self]/=2
    cap=np.minimum(1,1/np.maximum(h,1e-9)); id=np.flatnonzero(ok); nq=len(id)
    r=linprog(np.zeros(nq),A_eq=A[:,id],b_eq=qb,bounds=np.c_[np.zeros(nq),size[id]*cap[id]],method="highs")
    if r.status==2: return 0,nq,len(X)
    # y variables too
    N=len(X); Aeq=vstack([hstack([csr_matrix(A[:,id]),csr_matrix((len(iu),N))]),hstack([csr_matrix((len(iu),nq)),csr_matrix(A)])]).tocsr()
    Aub=hstack([identity(nq),csr_matrix((-cap[id],(np.arange(nq),id)),(nq,N))]).tocsr()
    r=linprog(np.zeros(nq+N),A_ub=Aub,b_ub=np.zeros(nq),A_eq=Aeq,b_eq=np.r_[qb,cb],bounds=np.c_[np.zeros(nq+N),np.r_[size[id],size]],method="highs")
    return {2:1,0:2}.get(r.status,9),nq,N
if __name__=="__main__":
    order=np.random.default_rng(1).permutation(len(items))[pt::pts]; cnt={}; left=[]
    for c,o in enumerate(order):
        d,i,k=items[o]; r,nq,N=solve(*dec(k)); cnt[r]=cnt.get(r,0)+1
        if r>=2: left.append((d,i,r,nq,N,len(dec(k)[0])))
        if time.time()-t0>TL: print("TIME",end=" "); break
    print("done",c+1,"of",len(order),"0=Q-LP infeasible,1=joint infeasible,2=feasible:",cnt,left[:4],round(time.time()-t0,1),flush=True)
    import json; json.dump([list(map(int,x)) for x in left],open(f"left_{n}_{pt}.json","w"))
