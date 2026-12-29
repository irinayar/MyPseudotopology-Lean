"""36 sites = 4 copies of a group H of order 9. Look for three mutually orthogonal 9-dimensional subspaces of 1^perp, each with a
regular simplex of ten +-1 vectors: x0 constant on the copies (three characters of Z2^2) and the H-shifts of x=(a_1,..,a_4).
Conditions: sum a_j=-s_j, sum of autocorrelations -4 at every d!=0; cross-correlations 0. Then list the +-1 vectors in the 8-dimensional rest."""
import numpy as np,itertools,sys,time
from collections import defaultdict
kind=sys.argv[1]; t0=time.time()
El=[(i,j) for i in range(3) for j in range(3)] if kind=="33" else [(i,) for i in range(9)]
mod=(3,3) if kind=="33" else (9,); idx={e:i for i,e in enumerate(El)}
sub=np.array([[idx[tuple((a-b)%m for a,b,m in zip(e,d,mod))] for e in El] for d in El])  # shift by d: x[sub[d]]
A={s:np.array([v for v in itertools.product((1,-1),repeat=9) if sum(v)==s]) for s in (1,-1)}
paf={s:np.array([[int(v@v[sub[d]]) for d in range(1,9)] for v in A[s]]) for s in A}
S=[(1,1,-1,-1),(1,-1,1,-1),(1,-1,-1,1)]; Q=[]
for s in S:
    T=[-x for x in s]; D=defaultdict(list)
    for i,p in enumerate(paf[T[0]]):
        for j,q in enumerate(paf[T[1]]): D[tuple(p+q)].append((i,j))
    L=[]
    for k,p in enumerate(paf[T[2]]):
        for l,q in enumerate(paf[T[3]]):
            for i,j in D.get(tuple(-4-p-q),()): L.append((i,j,k,l))
    L=np.array(L); Q.append(np.stack([A[T[j]][L[:,j]] for j in range(4)],1).astype(np.int16)); print(s,len(L),round(time.time()-t0,1),flush=True)
np.savez(f"q{kind}.npz",*Q)
