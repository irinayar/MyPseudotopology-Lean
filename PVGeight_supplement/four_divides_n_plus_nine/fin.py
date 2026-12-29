# final structures: exact parity test, then least number of patterns with d_x>0 by mixed integer programming
import sys,numpy as np; sys.path.insert(0,".")
from itertools import product; from collections import Counter
from scipy.optimize import milp,LinearConstraint,Bounds
from fractions import Fraction as Fr
n=int(sys.argv[1]);v=n//4
for t in map(int,sys.argv[2:]):
    L=eval(open("fin%d_%d.txt"%(n,t)).read()); C=Counter()
    for D,c in L:
        rep=[i for i in range(n) if all(D[i][j] for j in range(i))]; sz=[D[i].count(0) for i in rep]; m=len(rep)
        if sum(sz)!=n or any(sum(r)!=10*v+2 for r in D): raise SystemExit("bad")
        # exact: sum d_x (b.x)^2 = T(sum b)^2 - 2 b'Db; b over blocks entries -1,0,1
        E=np.array([[D[i][j] for j in rep] for i in rep]); bad=False
        for cut in range(3) if m>9 else [0]:
            r=9 if m>9 else m
            B=np.array(list(product((-1,0,1),repeat=r))); 
            if m>9: Z=np.zeros((len(B),m),int); Z[:,([*range(9)],[*range(m-9,m)],[*range(0,m,2)][:4]+[*range(1,m,2)][:5])[cut]]=B; B=Z
            S=B.sum(1); q=(5*v+1)*S*S-2*v*((B@E)*B).sum(1)
            if (q<np.where(S%2!=0,5*v+1,0)).any(): bad=True;break
        if bad: C["excluded by exact parity test"]+=1; continue
        Y=np.array([(1,)+y for y in product((1,-1),repeat=m-1)]); Y=Y[(Y@np.array(sz))==0]
        if len(Y)==0: C["no balanced pattern"]+=1; continue
        ij=[(i,j) for i in range(m) for j in range(i,m)]; A=np.array([Y[:,i]*Y[:,j] for i,j in ij],float); h=np.array([5+1/v-2*E[i,j] for i,j in ij]); N=len(Y)
        r=milp(np.r_[np.zeros(N),np.ones(N)],constraints=[LinearConstraint(np.hstack([A,0*A]),h,h),LinearConstraint(np.hstack([np.eye(N),-np.eye(N)]),-np.inf,0)],integrality=np.r_[np.zeros(N),np.ones(N)],bounds=Bounds(0,1),options={"time_limit":25})
        if r.status==2: C["no weights with d<=1"]+=1
        else: C["weights exist"]+=1; print("  t",t,"status",r.status,"patterns",N,"least number",r.fun,"bound",r.mip_dual_bound,"needed at most",2*v+6 if max(sz)>1 else n+8,"A",[z for i,z in zip(rep,sz) if c[i]>0],"B",[z for i,z in zip(rep,sz) if c[i]<0],flush=True)
    print("n",n,"t",t,"structures",len(L),dict(C),flush=True)
