"""Random x1 from the first list, x2, x3 from the others with all cross-correlations 0; then all +-1 vectors in the 8-dimensional rest."""
import numpy as np,itertools,sys,time,pickle
kind,seed,T=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]); rng=np.random.default_rng(seed); t0=time.time()
El=[(i,j) for i in range(3) for j in range(3)] if kind=="33" else [(i,) for i in range(9)]
mod=(3,3) if kind=="33" else (9,); idx={e:i for i,e in enumerate(El)}
sub=np.array([[idx[tuple((a-b)%m for a,b,m in zip(e,d,mod))] for e in El] for d in El])
z=np.load(f"q{kind}.npz"); Q=[z[f"arr_{i}"].reshape(-1,36).astype(np.float32) for i in range(3)]
sh=lambda x:np.array([x.reshape(4,9)[:,sub[d]].reshape(36) for d in range(9)])
S=[(1,1,-1,-1),(1,-1,1,-1),(1,-1,-1,1)]; x0=[np.repeat(s,9) for s in S]
def pm(B):   # +-1 vectors in the row space of B (rank r)
    M=B.astype(float).copy(); r=0; piv=[]
    for c in range(M.shape[1]):
        p=r+np.argmax(abs(M[r:,c])) if r<len(M) else 0
        if r<len(M) and abs(M[p,c])>1e-6:
            M[[r,p]]=M[[p,r]]; M[r]/=M[r,c]
            for i in range(len(M)):
                if i!=r: M[i]-=M[i,c]*M[r]
            piv.append(c); r+=1
    M=M[:r]; C=np.array(list(itertools.product((1,-1),repeat=r-1))); C=np.hstack([np.ones((len(C),1)),C]); Y=C@M
    return r,Y[(abs(abs(Y)-1)<1e-6).all(1)].round().astype(int)
found=[]; tried=0; hist={}
while time.time()-t0<T:
    x1=Q[0][rng.integers(len(Q[0]))]; tried+=1; X1=sh(x1); c=[]
    for q in Q[1:]:
        L=np.arange(len(q))
        for d in range(9): L=L[abs(q[L]@X1[d])<.5]
        # one per shift class
        K={}; 
        for i in L: K.setdefault(max(tuple(r) for r in sh(q[i])),i)
        c.append(q[list(K.values())])
    if not len(c[0]) or not len(c[1]): continue
    ok=np.ones((len(c[0]),len(c[1])),bool)
    for d in range(9): ok&=abs(c[0]@np.array([sh(v)[d] for v in c[1]]).T)<.5
    for i,j in zip(*np.nonzero(ok)):
        G=np.vstack([np.vstack([x0[0],X1]),np.vstack([x0[1],sh(c[0][i])]),np.vstack([x0[2],sh(c[1][j])]),np.ones((1,36))])
        u,s,vt=np.linalg.svd(G); rk=(s>1e-6).sum(); r,Y=pm(vt[rk:]); assert rk==28 and r==8
        hist[len(Y)]=hist.get(len(Y),0)+1
        if len(Y): found.append((G.astype(int),Y))
print(kind,seed,"x1 tried",tried,"triples with n pm-vectors in the rest",dict(sorted(hist.items())),flush=True)
pickle.dump(found,open(f"f{kind}_{seed}.pkl","wb"))
