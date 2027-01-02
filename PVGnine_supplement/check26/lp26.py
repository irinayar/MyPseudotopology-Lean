# Independent floating-point check of the 26-class case of S(18): structure C = 24I - 2J + 4P (six triples).
import numpy as np, itertools, sys, time
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack, hstack, identity
n=18; t0=time.time()
X=[]
for c in itertools.combinations(range(1,18),8):
    x=-np.ones(n); x[0]=1; x[list(c)]=1; X.append(x)
X=np.array(X); m=len(X); assert m==24310
P=np.zeros((n,n))
for b in range(6): P[3*b:3*b+3,3*b:3*b+3]=1
I=np.eye(n); J=np.ones((n,n))
C=24*I-2*J+4*P; Q=C-22.5*I+1.25*J
ev=np.linalg.eigvalsh(Q); print('eigenvalues of Q', np.round(sorted(set(np.round(ev,6))),4))
Qi=np.linalg.inv(Q+J); h=np.einsum('ij,jk,ik->i',X,Qi,X); u=np.minimum(1,1/h)
iu=np.triu_indices(n)
F=np.array([np.outer(x,x)[iu] for x in X]).T   # 171 x m
const=np.array([np.all(x.reshape(6,3)==x.reshape(6,3)[:,:1]) for x in X]); H=np.flatnonzero(const); print('constant classes',len(H))
# variables: q (m), nvar (m)
Aeq=np.vstack([np.hstack([F,np.zeros_like(F)]), np.hstack([np.zeros_like(F),F]), np.r_[np.zeros(m),np.ones(m)][None,:]])
beq=np.r_[Q[iu],C[iu],26]
Aub=np.hstack([np.eye(m)*0,np.eye(m)*0])  # placeholder not used
from scipy.sparse import diags
Aub=hstack([identity(m),-diags(u)]).tocsr()   # q - u n <= 0
bub=np.zeros(m)
def run(k):
    rows=[Aub]; rhs=[bub]
    e=np.zeros(2*m); e[H]=9+k; rows.append(csr_matrix(e)); rhs.append([7*k])     # (9+k) sum_H q <= 7k
    Ae=np.vstack([Aeq, np.r_[np.zeros(m), const.astype(float)][None,:]]); be=np.r_[beq,k]
    r=linprog(np.zeros(2*m),A_ub=vstack(rows).tocsr(),b_ub=np.concatenate([np.ravel(x) for x in rhs]),A_eq=Ae,b_eq=be,bounds=[(0,None)]*m+[(0,1)]*m,method='highs')
    return r.status, r.message
res={}
for k in range(0,11):
    s,msg=run(k); res[k]=s; print('k',k,'status',s,msg[:60],'%.0f s'%(time.time()-t0),flush=True)
# without the k-split and without the (9+k) inequality: is the plain relaxation feasible?
r=linprog(np.zeros(2*m),A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=beq,bounds=[(0,None)]*m+[(0,1)]*m,method='highs'); print('plain relaxation status',r.status,r.message[:60])
