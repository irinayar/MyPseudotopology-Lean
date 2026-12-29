# direct search for 28 balanced vectors + masses: local search on supports, using an LP-free test
# usage: ls.py n r seconds seed ; minimise distance from target by multiplicative/NNLS steps with cap M
import sys,time,numpy as np
from scipy.optimize import lsq_linear
n,r,TL,seed=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]); rng=np.random.default_rng(seed); t0=time.time()
M=(n-2)/((n-1)*(n+2)); T=n/(n-1)*np.eye(n)-1/(n-1); iu=np.triu_indices(n,1); b=np.r_[T[iu],1.0]
def col(X): return np.vstack([(X[:,iu[0]]*X[:,iu[1]]).T,np.ones(len(X))]).astype(float)
def fit(X):
    s=lsq_linear(col(X),b,(0,M),method="bvls",max_iter=60); return 2*s.cost,s.x
def rnd(): x=np.ones(n,int); x[rng.permutation(n)[:n//2]]=-1; return x
best=9
while time.time()-t0<TL:
    X=np.array([rnd() for _ in range(r)]); f,p=fit(X); Te=0.02; k=0
    while time.time()-t0<TL and k<6000:
        k+=1; Te=0.02*0.999**k; j=rng.integers(r); Y=X.copy()
        if rng.random()<.15 and p[j]<1e-9: Y[j]=rnd()
        else:
            u=rng.choice(np.flatnonzero(Y[j]>0)); v=rng.choice(np.flatnonzero(Y[j]<0)); Y[j,u]=-1; Y[j,v]=1
        g,q=fit(Y)
        if g<f or rng.random()<np.exp((f-g)/Te): X,f,p=Y,g,q
        if f<best-1e-6: best=f
        if f<1e-12: print("FOUND",X.tolist(),flush=True); sys.exit()
print("seed",seed,"best squared distance",best,"steps",k)
