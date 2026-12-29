import sys; sys.path.insert(0,'.'); from heavy import *
import collections
rng=np.random.default_rng(int(sys.argv[1])); K=collections.Counter(); t0=time.time(); hs=[]
while time.time()-t0<45:
    # random classes; a third of the runs take classes near each other so that the triple budgets are tight
    if rng.random()<.5: F=rng.choice(24310,28,replace=False)
    else:
        w=np.abs(X@X[rng.integers(24310)]); c=np.where(w>=6)[0]; F=rng.choice(c,28,replace=False)
    p=np.zeros(28,int); k=int(rng.integers(1,6)); p[:k]=rng.choice([4,6,8],k)
    while p.sum()<54:
        i=rng.integers(k,28)
        if p[i]<4: p[i]+=2
    C=X[F].T@X[F]; M2=(X[F].T*p)@X[F]; assert (M2%2==0).all() and p.sum()==54
    a,s,h=solve(None,40,(C,M2//2)); K[a]+=1; hs.append(h)
print(dict(K),min(hs),max(hs))
