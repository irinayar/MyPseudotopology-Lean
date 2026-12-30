"""Writes certificates for the exclusions of fewpat.py, so that checkcert.py can check them without linear programs.
usage: makecert.py r processes [types]      output cert<r>/<type>.npz"""
import os,sys; os.environ['OPENBLAS_NUM_THREADS']='1'
a=sys.argv[1:]; sys.argv=['fewpat.py',a[0]]
import pickle,time
import numpy as np
from multiprocessing import Pool
from scipy.optimize import linprog
from fewpat import LP,B,iu,matrix
QF=10**6
def setup(X):
    r=len(X); Z=B[(abs(B@X.T)==2).all(1)]; G=X.T@X; A=np.r_[(Z[:,iu[0]]*Z[:,iu[1]]).T,np.ones((1,len(Z)),np.int64)]; return A,np.r_[-10-8*G[iu],170-8*r],29-r
def ub(A,b,z,y,q,U,mu,N):
    "v_z <= return/QF from integers y (unit 1/q); U: old integer bounds (unit 1/QF), mu>=0 for sum v/u<=N"
    d=-(y@A)*QF; d[z]+=q*QF
    if mu: d=d-np.array([mu*QF*QF//x for x in U.tolist()],dtype=np.int64)
    s=int(y@b)*QF*QF+mu*N*QF*QF+sum(int(d[k])*int(U[k]) for k in np.nonzero(d>0)[0])      # q*QF*QF*v_z <= s
    return -(-s//(q*QF))
def margin(A,b,y,l,U,N): return int(y@b)*QF-N*l-sum(max(0,int(p)*int(u)-l) for p,u in zip((y@A).tolist(),U.tolist()))
def final(A,b,U,N):
    m=len(U); u=U/QF; r=linprog(np.r_[-b.astype(float),N,u],A_ub=np.c_[A.T.astype(float),-1/u,-np.eye(m)],b_ub=np.zeros(m),bounds=[(-1,1)]*len(b)+[(0,None)]*(1+m),method='highs')
    y=np.array([int(round(t*QF)) for t in r.x[:len(b)]],dtype=np.int64); l=max(0,int(round(r.x[len(b)]*QF*QF))); return y,l
def job(t):
    t0=time.time(); X=matrix(pickle.load(open(f'types{R}.pkl','rb'))[t]); A,b,N=setup(X); m=A.shape[1]; Af=A.astype(float); bf=b.astype(float); U=np.full(m,8*QF,np.int64); out={}
    P=LP(Af,bf,np.full(m,8.)); D=np.zeros((m,len(b)))
    for z in range(m):
        w,y=P.solve(z); D[z]=-y if w.endswith('kOptimal') else 0
    for q in (200,1000,10**4,10**5,10**6):
        Y=np.rint(D*q).astype(np.int64); V=np.array([min(8*QF,max(QF//100,ub(A,b,z,Y[z],q,U,0,N))) for z in range(m)]); y,l=final(A,b,V,N); g=margin(A,b,y,l,V,N)
        if g>0: break
    if g>0:
        W=np.full(m,8*QF,np.int64); need=((y@A)*(8*QF)>l)&(V<8*QF); W[need]=V[need]; ok=margin(A,b,y,l,W,N)>0; assert ok
        z=np.nonzero(need)[0]; np.savez_compressed(f'cert{R}/{t}.npz',y=y,l=np.array([l]),rounds=np.array([1]),q0=np.array([q]),z0=z.astype(np.int16),Y0=Y[z].astype(np.int32),mu0=np.zeros(len(z),np.int64)); return t,'ok',m,len(z),q,round(time.time()-t0)
    q=QF; Y=np.rint(D*q).astype(np.int64); U=np.array([min(8*QF,max(QF//100,ub(A,b,z,Y[z],q,U,0,N))) for z in range(m)]); z=np.arange(m)
    out=dict(q0=np.array([q]),z0=z.astype(np.int16),Y0=Y.astype(np.int32),mu0=np.zeros(m,np.int64))
    for k in range(1,5):
        P=LP(Af,bf,U/QF,QF/U,N); Y=np.zeros((m,len(b)),np.int64); mu=np.zeros(m,np.int64); V=U.copy()
        for z in range(m):
            w,y=P.solve(z)
            if not w.endswith('kOptimal'): continue
            y=np.rint(-y*QF).astype(np.int64); mu[z]=max(0,int(y[-1])); Y[z]=y[:-1]; V[z]=min(int(U[z]),max(QF//100,ub(A,b,z,Y[z],QF,U,int(mu[z]),N)))
        U=V; out.update({f'q{k}':np.array([QF]),f'z{k}':np.arange(m).astype(np.int16),f'Y{k}':Y.astype(np.int64),f'mu{k}':mu}); y,l=final(A,b,U,N)
        if margin(A,b,y,l,U,N)>0:
            np.savez_compressed(f'cert{R}/{t}.npz',y=y,l=np.array([l]),rounds=np.array([k+1]),**out); return t,'ok',m,m,QF,round(time.time()-t0)
    return t,'OPEN',m,0,QF,round(time.time()-t0)
R=int(a[0])
if __name__=='__main__':
    os.makedirs(f'cert{R}',exist_ok=True); n=len(pickle.load(open(f'types{R}.pkl','rb'))); I=[int(x) for x in a[2].split(',')] if len(a)>2 else range(n)
    I=[i for i in I if not (R==7 and i in (204,216,218)) and not os.path.exists(f'cert{R}/{i}.npz')]
    with Pool(int(a[1])) as p:
        for r in p.imap_unordered(job,I): print(*r,flush=True)
