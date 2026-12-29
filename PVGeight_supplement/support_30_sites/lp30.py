import numpy as np, itertools, sys, time
from math import comb
from collections import Counter,defaultdict
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
n=30;eps=1/7;kap=40/7
def structs():
    out=[]
    for f in itertools.combinations_with_replacement(range(6,-1,-1),5):   # f = number of A sites in each block of 6
        if sum(f)==15:
            g=tuple(sorted((6-x for x in f),reverse=True))
            out.append((f,g))
    reps=[f for f,g in out if f>=g]; return len(out),reps
def data(blocks):    # blocks: list of (a,b); all complete; returns types, multiplicities, features, targets
    kinds=sorted(set(blocks),reverse=True); cnt=[blocks.count(k) for k in kinds]
    per=[[(a-2*i,b-2*j,comb(a,i)*comb(b,j)) for i in range(a+1) for j in range(b+1)] for a,b in kinds]
    opts=[]
    for p,c in zip(per,cnt):
        o=[]
        for ms in itertools.combinations_with_replacement(range(len(p)),c):
            m=1
            for k in ms: m*=p[k][2]
            r=1; left=c
            for v in Counter(ms).values(): r*=comb(left,v); left-=v
            o.append((sum(p[k][0]+p[k][1] for k in ms),m*r,[p[k][:2] for k in ms]))
        opts.append(o)
    # combine with total 0
    T=[(0,1,[])]
    for idx,o in enumerate(opts):
        if idx<len(opts)-1: T=[(s+t[0],m*t[1],l+t[2]) for s,m,l in T for t in o]
        else:
            by=defaultdict(list)
            for t in o: by[t[0]].append(t)
            T=[(0,m*t[1],l+t[2]) for s,m,l in T for t in by[-s]]
    Z=np.array([l for _,_,l in T],float)      # types x blocks x 2
    mult=np.array([m for _,m,_ in T],float)
    return kinds,cnt,Z,mult
def solve(blocks,verbose=True,extra=None):
    kinds,cnt,Z,mult=data(blocks); N=len(Z); nb=len(blocks)
    kk=[i for i,c in enumerate(cnt) for _ in range(c)]
    a=np.array([kinds[k][0] for k in kk]);b=np.array([kinds[k][1] for k in kk])
    size=np.stack([a,b],1).reshape(-1); col=np.array([1,-1]*nb); z=Z.reshape(N,-1); m=len(size)
    def target(diag,J):     # 1_u^T X 1_v for X=diag I - J J + cc^T + 4U
        X=np.zeros((m,m))
        for u in range(m):
            for v in range(m):
                X[u,v]=(-J+col[u]*col[v]+(4 if u//2==v//2 else 0))*size[u]*size[v]+((diag-4)*size[u] if u==v else 0)
        return X
    TC,TQ=target(40,2),target(kap,1-eps)
    # rho=1/x^T(Q+J)^{-1}x : x = part means + rest;  on the rest Q=(kap-4)
    keep=size>0; B=(kap-4)*np.diag(size[keep].astype(float))+(np.outer(col,col)[np.ix_(keep,keep)]-(1-eps)+1+4*np.array([[u//2==v//2 for v in range(m)] for u in range(m)],float)[np.ix_(keep,keep)])*np.outer(size[keep],size[keep])
    # quadratic form: x=sum (z_u/size_u)1_u + rest ; x^T Q^{-1} x = w^T G^{-1} w + |rest|^2/(kap-4), w=z (inner products with 1_u), G=1_u^T(Q+J)1_v
    G=np.linalg.inv(B); zk=z[:,keep]; h=np.einsum('ti,ij,tj->t',zk,G,zk)+(n-(zk**2/size[keep]).sum(1))/(kap-4)
    rho=np.minimum(1,1/h)
    # aggregated equations: orbits of pairs of parts under permutation of equal blocks
    cls=defaultdict(list)
    for u in range(m):
        for v in range(u,m):
            if size[u]*size[v]==0: continue
            ku,kv=(kk[u//2],u%2),(kk[v//2],v%2); same=u//2==v//2
            cls[(min(ku,kv),max(ku,kv),same)].append((u,v))
    rows=[];tc=[];tq=[]
    for key,l in cls.items():
        rows.append(sum(z[:,u]*z[:,v] for u,v in l)); tc.append(sum(TC[u,v] for u,v in l)); tq.append(sum(TQ[u,v] for u,v in l))
    rows.append(np.ones(N)); tc.append(39); tq.append(41/7)
    F=np.array(rows); sc=np.abs(F).max(1); F=F/sc[:,None]; tc=np.array(tc)/sc; tq=np.array(tq)/sc; L=len(F)
    # variables n_t in[0,mult], q_t in [0,rho n_t]: substitute q=rho*p, n=p+r
    A=np.vstack([np.hstack([F,F]),np.hstack([F*rho,0*F])]); be=np.r_[tc,tq]
    # phase one: minimise L1 violation
    K=2*L; c=np.r_[np.zeros(2*N),np.ones(2*K)]; Ae=np.hstack([A,np.eye(K),-np.eye(K)])
    small=np.where(mult<39)[0]; Au=None;bu=None
    if len(small):
        Au=np.zeros((len(small),2*N+2*K)); 
        for i,t in enumerate(small): Au[i,t]=Au[i,N+t]=1
        Au=csr_matrix(Au); bu=mult[small]
    t0=time.time(); r=linprog(c,A_ub=Au,b_ub=bu,A_eq=Ae,b_eq=be,bounds=(0,None),method="highs-ds",options={"time_limit":50})
    res=(r.fun,)
    x=r.x
    if verbose: print(blocks,"types",N,"eq",K,"violation",None if r.fun is None else round(r.fun,6),r.status,round(time.time()-t0,1),"s",flush=True)
    return r,Z,rho,mult,list(cls.items()),sc,L,m,size,small
if __name__=="__main__":
    tot,reps=structs()
    if sys.argv[1]=="list": print(tot,len(reps),reps)
    else:
        k,w=int(sys.argv[1]),int(sys.argv[2])
        for i,f in enumerate(reps):
            if i%w==k: solve([(x,6-x) for x in f])
