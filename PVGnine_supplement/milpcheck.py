"""A second method for the three matrices of minusfive.py: integer linear programs in floating point (a check, not a proof).
For each pair of sites i,j: is there a choice of the other patterns with z_i=z_j that satisfies the table in the proof of
Proposition 1.22 (ii)?  Variables: 0 or 1 for each pattern, its deficit, and 0 or 1 for each of the four sites k.
If a solution violates a bound for two patterns, this bound is added and the program is solved again.
usage: milpcheck.py matrix i,j [i,j ...]     for example  milpcheck.py 204 0,3 4,7       (needs types7.pkl)"""
import os,sys,pickle,itertools,time; os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np, scipy.sparse as sp
from scipy.optimize import milp,LinearConstraint,Bounds
t=int(sys.argv[1]); prs=[tuple(map(int,q.split(','))) for q in sys.argv[2:]]
X=np.array([c for c,n in pickle.load(open('types7.pkl','rb'))[t] for _ in range(n)]).T
Z=np.array([[1 if i in s else -1 for i in range(18)] for s in map(set,itertools.combinations(range(18),9))]); Z=Z[(abs(Z@X.T)==2).all(1)]
y=np.c_[np.ones(len(Z)),Z]; M=np.zeros((19,19)); M[0,0]=170; M[1:,1:]=180*np.eye(18)-10
for x in X: q=np.r_[1,x]; M-=8*np.outer(q,q)
M[1:,1:]+=10*np.ones((18,18))              # does not change the form on sum 0
K=y@np.linalg.pinv(M)@y.T; d=np.diag(K); u=np.minimum(np.where((Z@X.T>0).any(1),7,8),1/d)
def pd(a,b):  # deficit of a and b by a fine grid
    v=np.linspace(1e-6,u[a],40001); w=1/(d[b]+K[a,b]**2/np.maximum(1/v-d[a],1e-12)); return 16-(v+np.minimum(w,u[b])).max()-1e-3
for i,j in prs:
    t0=time.time(); ag=np.nonzero(Z[:,i]==Z[:,j])[0]; m=len(ag); H=X[X[:,i]==X[:,j]]; ck=[k for k in range(18) if k not in(i,j)]; Y=Z[ag]; dl=8-u[ag]; n=2*m+16
    R=[];lo=[];hi=[]
    def add(c,w,s,l,h): r=np.zeros(n); r[:m]=c; r[m:2*m]=w; r[2*m:]=s; R.append(r); lo.append(l); hi.append(h)
    O=np.zeros(m); O6=np.zeros(16)
    for a in (1,-1): f=Y[:,i]==a; add(f,O,O6,*[6-(H[:,i]==a).sum()]*2); add(O,f,O6,8,8)
    for e,k in enumerate(ck):
        s=np.zeros(16); s[e]=1; f=Y[:,k]==Y[:,i]; h=(H[:,k]==H[:,i]).sum(); add(f,O,-s,5-h,5-h); add(O,f,-8*s,5,5); add(O,~f,8*s,11,11)
    L=[sp.csr_matrix(np.array(R)),sp.hstack([-sp.diags(dl),sp.identity(m),sp.csr_matrix((m,16))]),sp.hstack([-8*sp.identity(m),sp.identity(m),sp.csr_matrix((m,16))])]
    lo+= [0]*m+[-np.inf]*m; hi+=[np.inf]*m+[0]*m; cuts=0; res='?'
    while 1:
        r=milp(np.zeros(n),constraints=LinearConstraint(sp.vstack(L).tocsr(),lo,hi),integrality=np.r_[np.ones(m),np.zeros(m),np.ones(16)],bounds=Bounds(np.zeros(n),np.r_[np.ones(m),np.full(m,8),np.ones(16)]),options=dict(time_limit=max(1,240-(time.time()-t0))))
        if r.status==2: res='infeasible'; break
        if r.x is None: res='time limit'; break
        c=np.nonzero(r.x[:m]>.5)[0]; new=0
        for a,b in itertools.combinations(c,2):
            D=99 if (Y[a]==-Y[b]).all() else pd(ag[a],ag[b])
            if D>r.x[m+a]+r.x[m+b]+1e-5:
                q=np.zeros(n); q[[a,b]]=-min(D,17); q[[m+a,m+b]]=1; L.append(sp.csr_matrix(q)); lo.append(-min(D,17)); hi.append(np.inf); new+=1
        cuts+=new
        if not new: res='FEASIBLE for these conditions'; break
        if time.time()-t0>240: res='time limit'; break
    print(t,(i,j),res,'cuts',cuts,round(time.time()-t0),flush=True)
