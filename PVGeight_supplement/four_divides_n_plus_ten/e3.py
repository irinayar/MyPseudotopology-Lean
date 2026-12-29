import sys; sys.path.insert(0,sys.argv[1])
from e8 import *
import numpy as np
from scipy.optimize import linprog
r=35
for m in (30,42):
    for co in dom(r*m):
        w=vec(co); V=[v for v in R if ip(v,w)==4*r]
        if len(V)<2: continue
        A=np.array(V).T
        if np.linalg.matrix_rank(np.c_[A,np.array(w)])>np.linalg.matrix_rank(A): continue
        s=linprog(np.ones(len(V)),A_eq=A,b_eq=np.array(w),method='highs')
        if s.status==0: print(r,m,co,len(V),np.linalg.matrix_rank(A),flush=True)
