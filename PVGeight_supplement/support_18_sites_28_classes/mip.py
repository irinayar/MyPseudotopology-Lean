# usage: mip.py n timelimit d index [d index ...]
import sys,time,numpy as np, lp_core as L
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import csr_matrix,vstack,hstack,identity
import math
n=L.n; TL=float(sys.argv[2]); a=list(map(int,sys.argv[3:]))
for d,i in zip(a[::2],a[1::2]):
    P,Z,R=L.dec(np.load(f"full_{n}_{d}.npy")[i]); t0=time.time(); A,qb,cb,cap,size,id,X,own=L.build(P,Z,R); nq=len(id);N=len(X)
    Aeq=vstack([hstack([csr_matrix(A[:,id]),csr_matrix((len(qb),N))]),hstack([csr_matrix((len(qb),nq)),csr_matrix(A)])]).tocsr()
    Aub=hstack([identity(nq),csr_matrix((-cap[id],(np.arange(nq),id)),(nq,N))]).tocsr(); b=np.r_[qb,cb]
    r=milp(np.zeros(nq+N),constraints=[LinearConstraint(Aeq,b,b),LinearConstraint(Aub,-np.inf,0)],integrality=np.r_[np.zeros(nq),np.ones(N)],bounds=Bounds(0,np.r_[size[id],size]),options=dict(time_limit=TL))
    print(d,i,"Z",Z,"N",N,"status",r.status,r.message[:60],round(time.time()-t0,1),flush=True)
    if r.x is not None:
        y=np.round(r.x[nq:]).astype(int); print("FOUND",[(X[j].tolist(),int(y[j])) for j in np.flatnonzero(y)],flush=True)
