"""Laws on 18 sites with exactly 29 patterns: r of them cannot have the probability 4/85.  Unit of probability: 1/170.
For every type of r patterns from fewtypes.py (file types<r>.pkl) let z run over the other balanced classes that have the products
+-2 with the r patterns.  Their probabilities v_z satisfy sum v_z = 170-8r and sum v_z z_i z_j = -10-8G_ij, G = X^T X.
Step 1: a linear program for every z gives multipliers.  They are rounded to integers, and these prove v_z <= u_z.
Step 2: at most 29-r of the v_z are positive, so sum v_z/u_z <= 29-r.  Integer multipliers y with y.A_z <= l/u_z for all z and
y.b > (29-r) l contradict this.  Only the integer inequalities matter; the linear programs may be inexact.
Step 3, only if step 2 fails: the bounds are improved in rounds.  Now v_z<=u_z and sum v_z/u_z <= 29-r are used for every new bound,
and step 2 is repeated in the form y.b > (29-r) l + sum_z max(0, y.A_z - l/u_z) u_z.
Usage: fewpat.py r [step] [number of processes] [number of rounds] [list of types, for example 3,17]"""
import itertools,sys,time,pickle
import numpy as np
from collections import Counter
from scipy.optimize import linprog
from multiprocessing import Pool
from scipy.optimize._highspy import _core as hc
B=np.array([[1 if (i==0 or i in s) else -1 for i in range(18)] for s in map(set,itertools.combinations(range(1,18),8))],dtype=np.int64)
iu=np.triu_indices(18,1); Q=10**6
class LP:
    "maximise v_z over A v=b, 0<=v<=u, and w.v<=N if w is given; one simplex basis is reused for all z"
    def __init__(s,A,b,u,w=None,N=0):
        lo=b; up=b
        if w is not None: A=np.r_[A,w[None]]; lo=np.r_[b,0.]; up=np.r_[b,float(N)]
        m,n=A.shape; L=hc.HighsLp(); L.num_col_=n; L.num_row_=m; L.col_cost_=np.zeros(n); L.col_lower_=np.zeros(n); L.col_upper_=np.asarray(u,float); L.row_lower_=lo; L.row_upper_=up
        L.a_matrix_.format_=hc.MatrixFormat.kColwise; L.a_matrix_.num_col_=n; L.a_matrix_.num_row_=m
        L.a_matrix_.start_=np.arange(n+1,dtype=np.int32)*m; L.a_matrix_.index_=np.tile(np.arange(m,dtype=np.int32),n); L.a_matrix_.value_=A.T.ravel().astype(float)
        s.h=h=hc._Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1); h.setOptionValue('presolve','off'); h.setOptionValue('solver','simplex'); h.setOptionValue('simplex_strategy',1); h.passModel(L); h.run(); h.setOptionValue('simplex_strategy',4); s.last=None
    def solve(s,z):
        if s.last is not None: s.h.changeColCost(s.last,0.)
        s.h.changeColCost(z,-1.); s.last=z; s.h.run(); return str(s.h.getModelStatus()),np.array(s.h.getSolution().row_dual)
def excluded(A,b,U,N):
    "integers y, l>=0 with y.b*Q > N l + sum max(0, y.A_z*U_z - l), where u_z=U_z/Q"
    m=len(U); k=len(b); u=U/Q
    r=linprog(np.r_[-b.astype(float),N,u],A_ub=np.c_[A.T.astype(float),-1/u,-np.eye(m)],b_ub=np.zeros(m),bounds=[(-1,1)]*k+[(0,None)]*(1+m),method='highs')
    if r.status!=0: return False
    y=np.array([int(round(t*Q)) for t in r.x[:k]],dtype=object); l=max(0,int(round(r.x[k]*Q*Q))); a=y@A.astype(object)
    return int(y@b.astype(object))*Q>N*l+sum(max(0,int(p)*int(q)-l) for p,q in zip(a,U))
def better(A,b,U,N):
    "one round: new integer bounds U_z/Q"
    m=len(U); P=LP(A.astype(float),b.astype(float),U/Q,Q/U,N); V=U.copy(); V0=[int(x) for x in U]
    for z in range(m):
        w,y=P.solve(z)
        if not w.endswith('kOptimal'): continue
        y=np.rint(-y*Q); assert abs(y).max()<2**40; y=y.astype(np.int64); mu=max(0,int(y[-1])); y=y[:-1]
        d=-(y@A)-np.array([mu*Q//x for x in V0],dtype=np.int64); d[z]+=Q        # Q*v_z <= y.b + mu N + sum of max(0,d) v
        V[z]=min(V0[z],max(Q//100,int(y@b)+mu*N+1+sum(int(d[k])*V0[k] for k in np.nonzero(d>0)[0])//Q))
    return V
def matrix(t): return np.array([c for c,n in t for _ in range(n)],np.int64).T
ROUNDS=int(sys.argv[4]) if len(sys.argv)>4 else 4
def job(X):
    "X: the r patterns.  Returns the numbers for the output, and how the case is excluded"
    t0=time.time(); r0=len(X); N=29-r0; TOT=170-8*r0
    assert X.shape[1]==18 and not X.sum(1).any() and (X@X.T==20*np.eye(r0,dtype=int)-2).all()
    Z=B[(abs(B@X.T)==2).all(1)]; m=len(Z); G=X.T@X; A=np.r_[(Z[:,iu[0]]*Z[:,iu[1]]).T,np.ones((1,m),np.int64)]; b=np.r_[-10-8*G[iu],TOT]; Af=A.astype(float); bf=b.astype(float); U=np.zeros(m,np.int64)
    P=LP(A,bf,np.full(m,8.))
    for z in range(m):
        U[z]=8*Q; w,y=P.solve(z)
        if not w.endswith('kOptimal'): continue
        y=np.rint(-y*Q).astype(np.int64); assert abs(y).max()<2**40; d=-(y@A); d[z]+=Q            # Q*v_z <= y.b + sum of max(0,d) v
        U[z]=min(8*Q,max(Q//100,int(y@b)+8*int(np.maximum(0,d).sum())))
    s=np.sort(U)[::-1]; top=int(s[:N].sum()); info=(m,[round(x/Q,2) for x in s[:4].tolist()],round(top/Q,2),TOT)
    if top<TOT*Q: return info,'sum',round(time.time()-t0)
    ex=Q/U; r=linprog(np.r_[-bf,N],A_ub=np.c_[Af.T,-ex],b_ub=np.zeros(m),bounds=[(-1,1)]*len(b)+[(0,None)],method='highs')
    y=np.array([int(round(t*Q)) for t in r.x[:-1]],dtype=object); a=y@A.astype(object); l=max(0,max(int(p)*int(u) for p,u in zip(a,U)))   # y.A_z*U_z<=l for all z
    ok=int(y@b.astype(object))*Q>N*l
    if ok: return info,'certificate',round(time.time()-t0)
    if ROUNDS and excluded(A,b,U,N): return info,'certificate with bounds',round(time.time()-t0)
    tr=[]
    for k in range(ROUNDS):
        U=better(A,b,U,N); top=int(np.sort(U)[-N:].sum()); tr.append(round(top/Q,2))
        if top<TOT*Q or excluded(A,b,U,N): return info+(tr,),'certificate after %d rounds'%(k+1),round(time.time()-t0)
    return info+(tr,),'OPEN',round(time.time()-t0)
if __name__=='__main__':
    r=int(sys.argv[1]); st=int(sys.argv[2]) if len(sys.argv)>2 else 1; L=pickle.load(open(f'types{r}.pkl','rb')); I=[int(x) for x in sys.argv[5].split(',')] if len(sys.argv)>5 else range(0,len(L),st); J=[matrix(L[i]) for i in I]; t0=time.time(); C=Counter(); np_=int(sys.argv[3]) if len(sys.argv)>3 else 15
    with Pool(np_) as p:
        for i,(a,b,t) in zip(I,p.imap(job,J,chunksize=1)): C[b]+=1; print(i,'classes',a[0],'largest bounds',a[1],'sum of the',29-r,'largest',a[2],'needed',a[3],b,*a[4:],t,flush=True)
    print(r,'patterns:',len(J),'types',dict(C),'time',round(time.time()-t0))
