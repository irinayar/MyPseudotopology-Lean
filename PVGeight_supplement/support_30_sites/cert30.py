# multipliers for one structure: integers Y[u][v], Z[u][v] on pairs of parts, y0,z0; saved as json
import sys,json,numpy as np
from lp30 import *
tot,reps=structs(); k,w=int(sys.argv[1]),int(sys.argv[2])
for i,f in enumerate(reps):
    if i%w!=k: continue
    r,Z,rho,mult,cls,sc,L,m,size,small=solve([(x,6-x) for x in f],verbose=False)
    y=r.eqlin.marginals; y=np.r_[y[:L]/sc,y[L:]/sc]; y=y/abs(y).max()*10**9
    Y=[[0]*m for _ in range(m)];Zm=[[0]*m for _ in range(m)]
    for j,(key,l) in enumerate(cls):
        for u,v in l:
            for M,val in ((Y,int(round(y[j]))),(Zm,int(round(y[L+j])))):
                if u==v: M[u][u]=2*val
                else: M[u][v]=M[v][u]=val            # quadratic form z^T M z = 2 * functional
    json.dump({"f":f,"Y":Y,"Z":Zm,"y0":2*int(round(y[L-1])),"z0":2*int(round(y[2*L-1]))},open(f"c30_{i}.json","w"))
    print(i,f,"violation",round(r.fun,4),flush=True)
