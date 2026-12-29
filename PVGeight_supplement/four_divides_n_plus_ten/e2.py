import sys; sys.path.insert(0,sys.argv[1])
from e8 import *
import numpy as np
for r in (7,9,11,15,21):
    res=pickle.load(open('dom%d.pkl'%r,'rb'))
    for m,l in res.items():
        for co,k in l:
            w=vec(co); V=[v for v in R if ip(v,w)==4*r]; A=np.array(V)
            K=A@A.T//4; neg=(K<0).sum()//2
            rk=np.linalg.matrix_rank(A)
            # components of non-orthogonality
            print(r,m,co,'V',k,'rank',rk,'negpairs',neg,'row sums',sorted({int(x) for x in (K==1).sum(1)}))
