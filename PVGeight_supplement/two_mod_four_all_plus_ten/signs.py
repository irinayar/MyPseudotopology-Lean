# all sign matrices sigma (p rows, q columns, p<=q) with  Sigma+3I+tau J >= 0,  Sigma=[[0,s],[s^T,0]], tau=1/22 (n>=46)
# for each: n=-3*1^T M^+ 1 with M=2I+Sigma, if 1 is in the range of M
import sys,itertools,time,numpy as np
p=int(sys.argv[1]); lim=float(sys.argv[2]); tau=1/22
cols=np.array([[1-2*((c>>i)&1) for i in range(p)] for c in range(2**p)],float)
perm=np.array([[sum(((c>>i)&1)<<g[i] for i in range(p)) for c in range(2**p)] for g in itertools.permutations(range(p))],np.int32)
def canon(S):       # S: k x q array of codes
    out=set()
    for t in S:
        a=np.sort(perm[:,t],1); w=np.lexsort(a.T[::-1])[0]; out.add(tuple(a[w].tolist()))
    return np.array(sorted(out),np.int32).reshape(-1,S.shape[1])
def big(S):
    k,q=S.shape; m=p+q; X=np.zeros((k,m,m)); s=cols[S].transpose(0,2,1); X[:,:p,p:]=s; X[:,p:,:p]=s.transpose(0,2,1); return X
def ok(S):
    r=[]
    for i in range(0,len(S),20000):
        X=big(S[i:i+20000]); m=X.shape[1]; r.append(np.linalg.eigvalsh(X+3*np.eye(m)+tau)[:,0]>-1e-9)
    return np.concatenate(r)
found={}
t0=time.time(); S=np.zeros((1,0),np.int32); q=0
while len(S):
    q+=1; T=np.concatenate([np.repeat(S,2**p,0),np.tile(np.arange(2**p,dtype=np.int32),len(S))[:,None]],1)
    T=np.unique(np.sort(T,1),axis=0); T=T[ok(T)]; S=canon(T) if len(T) else T
    if len(S)==0: print("p",p,"q",q,"none",flush=True); break
    if q>=p:
        X=big(S)+2*np.eye(p+q); w,V=np.linalg.eigh(X); e=np.ones(p+q); c=np.einsum('kij,i->kj',V,e); z=abs(w)<1e-7
        inr=np.where(z,abs(c),0).max(1)<1e-7; n=-3*(np.where(z,0,c**2/np.where(z,1,w))).sum(1)
        for j in np.where(inr&(n>45.5))[0]:
            v=round(n[j])
            if abs(n[j]-v)<1e-6 and v%4==2: found.setdefault(v,[]).append((q,S[j].tolist()))
    print("p",p,"q",q,"matrices",len(S),"n so far",{k:len(v) for k,v in sorted(found.items())},round(time.time()-t0,1),"s",flush=True)
    if time.time()-t0>lim: print("TIME LIMIT"); break
import json; json.dump(found,open(f"found{p}.json","w"))
