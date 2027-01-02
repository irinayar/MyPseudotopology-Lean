# Collect vertices (basic solutions) of the set of boundary laws on 10 sites with small support, floating point.
import numpy as np,itertools,json,time,sys
from scipy.optimize import linprog
n=10; P=list(itertools.combinations(range(n),5)); Y=np.array([[int(i in y) for i in range(n)] for y in P])
A=np.array([Y[:,i]*Y[:,j] for i,j in itertools.combinations(range(n),2)]).astype(float); b=np.full(45,8/36)
rng=np.random.default_rng(int(sys.argv[1])); T=float(sys.argv[2]); t=time.time(); V={}
def key(I):
    # invariant under permutations of sites: sorted degree data of the support
    S=Y[I]; deg=sorted(map(tuple,np.sort((S@S.T),axis=1))); return (len(I),str(deg))
cnt=0
while time.time()-t<T:
    I=np.arange(len(P)); w=rng.random(len(P)); last=None
    if rng.random()<.5: I=np.sort(rng.choice(len(P),int(rng.integers(len(P)//4,len(P))),replace=False))
    for _ in range(15):
        s=linprog(w[I],A_eq=A[:,I],b_eq=b,bounds=(0,None),method='highs-ds')
        if s.status: break
        p=np.zeros(len(P)); p[I]=s.x; J=np.flatnonzero(p>1e-9); k=len(J); cnt+=1
        if k<=23 and np.linalg.matrix_rank(A[:,J])==k:
            kk=key(J)
            if kk not in V: V[kk]=J.tolist()
        if k==last: break
        last=k; w=1/(p+rng.choice([.001,.003,.01,.03]))*(1+.3*rng.random(len(P)))
from collections import Counter
print('LPs',cnt,'vertex classes by support',sorted(Counter(k for k,_ in V).items()),flush=True)
json.dump([v for v in V.values()],open('vert_%s.json'%sys.argv[1],'w'))
