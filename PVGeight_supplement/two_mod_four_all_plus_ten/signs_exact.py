# usage: signs_exact.py n0 .  All p x q sign matrices s (1<=p<=q) with  R = [[0,s],[s^T,0]] + 3I + (2/(n0-2))J >= 0.
# every rejection has an integer vector v with v^T R v < 0, checked in integer arithmetic. Output lists_n0.json
import sys,itertools,time,json,numpy as np
n0=int(sys.argv[1]); d=n0-2          # d*R = d*Sigma + 3d I + 2J is an integer matrix
t0=time.time(); rej=0; mxv=-10**18
def perms(p): return np.array([[sum(((c>>i)&1)<<g[i] for i in range(p)) for c in range(2**p)] for g in itertools.permutations(range(p))],np.int16) if p<=5 else fastperms(p)
def fastperms(p):
    G=np.array(list(itertools.permutations(range(p))),np.int64); out=np.zeros((len(G),2**p),np.int32)
    for i in range(p): out+=(((np.arange(2**p)>>i)&1)[None,:]<<G[:,i][:,None]).astype(np.int32)
    return out
def canon(S,P,seen):
    for t in S:
        a=np.sort(P[:,t],1); idx=np.arange(len(a))
        for j in range(a.shape[1]):
            c=a[idx,j]; idx=idx[c==c.min()]
            if len(idx)==1: break
        seen.add(tuple(a[idx[0]].tolist()))
def full(S,p):
    k,q=S.shape; m=p+q; s=1-2*((S[:,None,:]>>np.arange(p)[None,:,None])&1); X=np.zeros((k,m,m),np.int64); X[:,:p,p:]=s; X[:,p:,:p]=s.transpose(0,2,1)
    return d*X+3*d*np.eye(m,dtype=np.int64)+2
def keep(S,p):
    global rej,mxv
    out=np.ones(len(S),bool)
    for a in range(0,len(S),20000):
        X=full(S[a:a+20000],p); w,V=np.linalg.eigh(X.astype(float)); v=V[:,:,0]
        for sc in (30,1000,30000):
            z=np.rint(v*sc).astype(np.int64); val=np.einsum('ki,kij,kj->k',z,X,z); new=(val<0)&out[a:a+20000]
            out[a:a+20000][new]=False
            if new.any(): mxv=max(mxv,int(val[new].max()))
        # anything clearly negative must have been rejected
        assert not (out[a:a+20000]&(w[:,0]<-1e-6*d)).any()
    rej+=int((~out).sum()); return out
def extend(S,p,P):
    T=np.concatenate([np.repeat(S,2**p,0),np.tile(np.arange(2**p,dtype=S.dtype),len(S))[:,None]],1); T=np.unique(np.sort(T,1),axis=0); T=T[keep(T,p)]
    seen=set(); canon(T,P,seen); return np.array(sorted(seen),np.int64).reshape(-1,S.shape[1]+1)
def transpose(S,p):   # p x q codes -> q x p codes
    q=S.shape[1]; return np.array([[sum(((int(r[j])>>i)&1)<<j for j in range(q)) for i in range(p)] for r in S],np.int64).reshape(-1,p)
res={}; prev=None; p=1
while True:
    P=perms(p); S=np.zeros((1,0),np.int64) if p==1 else transpose(prev,p-1)     # p x (p-1)
    q=S.shape[1]; nxt=None
    while True:
        S=extend(S,p,P); q+=1
        if len(S)==0: break
        res[f"{p},{q}"]=S.tolist()
        if q==p+1: nxt=S
    print("p",p,{k:len(v) for k,v in res.items() if k.startswith(f"{p},")},"rejections",rej,round(time.time()-t0,1),"s",flush=True)
    if nxt is None: break      # no p x (p+1): then no (p+1) x (p+1) either
    prev=nxt; p+=1
json.dump(res,open(f"lists_{n0}.json","w")); print("n0",n0,"matrices",sum(map(len,res.values())),"exact rejections",rej,"largest value of d*v^T R v",mxv)
