import sys; sys.path.insert(0,sys.argv[1])
from e8 import *
import numpy as np
from scipy.optimize import linprog
# exceptional or not: any component inside E8; m even, m<=2r+2
for r in (7,9,11,15,21,35):
    tot=0; res={}
    for m in range(2,2*r+3,2):
        for co in dom(r*m):
            w=vec(co); V=[v for v in R if ip(v,w)==4*r]
            if not V: continue
            A=np.array(V).T; s=linprog(np.ones(len(V)),A_eq=A,b_eq=np.array(w),method='highs')
            if s.status==0: res.setdefault(m,[]).append((co,len(V)))
    print(r,2*r+2,{m:len(x) for m,x in res.items()},flush=True)
    pickle.dump(res,open('dom%d.pkl'%r,'wb'))
