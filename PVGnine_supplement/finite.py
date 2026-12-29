# final step: 9*(sum over V\K) - sum l_x xx^T is never positive semidefinite (integers; each case refuted by an integer vector)
import itertools,numpy as np,collections
V=[np.array([1 if i in t else -1 for i in range(6)]) for t in itertools.combinations(range(6),3) if 0 in t]; assert len(V)==10
assert (sum(np.outer(v,v) for v in V)==12*np.eye(6,dtype=int)-2).all()
U=np.array([u+(0,) for u in itertools.product(range(-2,3),repeat=5) if any(u)])
sq=np.array([(U@v)**2 for v in V]); n=collections.Counter(); bad=0
for k in (5,6):
    for K in itertools.combinations(range(10),k):
        if np.linalg.matrix_rank(np.array([V[i] for i in K]))<5: continue
        n[k,'sets']+=1; base=9*sq[[i for i in range(10) if i not in K]].sum(0)
        for l in itertools.product(range(9-k),repeat=k):
            if sum(l)==10: n[k,'cases']+=1; bad+=not (base-np.array(l)@sq[list(K)]).min()<0
print(dict(n),'not refuted',bad)
