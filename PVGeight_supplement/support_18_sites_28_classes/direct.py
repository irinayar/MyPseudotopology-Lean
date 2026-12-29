# is there a law on 10 sites with exactly 20 used classes?  integer program without any use of the structure theory,
# and the same question structure by structure
import itertools,time,sys,numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds
n=10; r0=20; X=np.array([[1 if (i==0 or i in c) else -1 for i in range(n)] for c in itertools.combinations(range(1,n),4)]); N=len(X)
M=(n-2)/((n-1)*(n+2)); iu=np.triu_indices(n,1); A=(X[:,iu[0]]*X[:,iu[1]]).T.astype(float); delta=1e-4
def go(C,seed=0):
    # p=M(y-q), q<=(1-delta)y
    I=np.eye(N); Z=np.zeros((N,N)); rows=[np.hstack([-A,A]),np.hstack([np.zeros((1,N)),np.ones((1,N))]),np.hstack([np.ones((1,N)),np.zeros((1,N))])]
    b=np.r_[-np.ones(A.shape[0])/(n-1)/M,r0,r0-1/M]
    cons=[LinearConstraint(np.vstack(rows),b,b),LinearConstraint(np.hstack([I,-(1-delta)*I]),-np.inf,0)]
    if C is not None: cons.append(LinearConstraint(np.hstack([np.zeros(A.shape),A]),C[iu],C[iu]))
    c=np.random.default_rng(seed).random(2*N)*(seed>0)
    return milp(c,constraints=cons,integrality=np.r_[np.zeros(N),np.ones(N)],bounds=Bounds(0,1),options=dict(time_limit=30))
t=time.time(); r=go(None); print("direct:",r.status,r.message[:50],round(time.time()-t,1),flush=True)
if r.x is not None:
    Y=X[r.x[N:]>.5]; print(np.array(Y.T@Y))
sys.argv=["x","10"]; import lp_core as L
for d,i,k in L.items:
    P,Zz,R=L.dec(k); own,Q=L.mats(P,Zz,R); C=np.rint(Q+(n/(n-1)*np.eye(n)-np.ones((n,n))/(n-1))/M); r=go(C); print("structure d",d,Zz,"status",r.status,"law found" if r.x is not None else r.message[:40],flush=True)
