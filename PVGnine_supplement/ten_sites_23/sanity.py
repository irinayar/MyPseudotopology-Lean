# Sanity test of five.py's finder: plant known positive 5-dependencies? Instead: compare with an independent brute-force
# rank test on a random subsample of 5-sets containing sampled 4-circuits and random 5-sets.
import numpy as np,itertools,json,sys
from scipy.optimize import linprog
n=10; Pt=list(itertools.combinations(range(n),5)); Y=np.array([[int(i in y) for i in range(n)] for y in Pt])
A=np.array([Y[:,i]*Y[:,j] for i,j in itertools.combinations(range(n),2)]).astype(float)
T=np.array(json.load(open('vert_1.json'))[1]); out=np.setdiff1d(np.arange(252),T)
# the 22-law extension sets: 4-sets P with positive dependency => law with support T u P (22 patterns)
U,s,Vt=np.linalg.svd(A[:,T]); Q=U[:,18:]; u=Q.T@A[:,out]
rng=np.random.default_rng(5); found=set()
for _ in range(2000):
    r=linprog(rng.random(len(out))*(rng.random(len(out))<.5)+1e-3,A_eq=np.vstack([u,np.ones(len(out))]),b_eq=np.r_[np.zeros(27),1],bounds=(0,None),method='highs-ds')
    if r.status==0:
        I=np.flatnonzero(r.x>1e-9)
        if len(I)<=5: found.add(tuple(I))
print('small positive circuits found by LP sampling:',sorted(found))
# exact rank of T u P with integers for each: must be 22 (or less)
for I in found:
    M=A[:,np.r_[T,out[list(I)]]]; print(len(I),np.linalg.matrix_rank(M))
