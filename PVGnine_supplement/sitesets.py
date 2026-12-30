"""The 11973 sets of six patterns of sixsets.py with the inequalities at the sites.  Unit of probability: 1/170.
Six patterns with x_i=x_j!=x_k have together the probability 45, so each v_x is between 5 and 8.  Let B_l=1 if X_l=1, B_l=0 otherwise.
For integers b_1..b_18,k the number F = sum b_l B_l - k is an integer, so F(F-1)>=0, and
   sum_x v_x F(x)(F(x)-1) <= 170 E[F(F-1)] = 40 s^2 + 45 q - 85(2k+1)s + 170k(k+1),   s = sum b_l, q = sum b_l^2.
A set is excluded if a combination of such inequalities with integer multipliers >=0 is false for all v with 5<=v_x<=8 and sum 45.
closest.c and the linear programs (floating point) propose the inequalities and the multipliers.  The function false_for_all uses only Python integers.
sitesets.py N    search with N processes, writes sitecert.npz (compile closest.c first)
sitesets.py      check sitecert.npz with integers only"""
import os,sys; os.environ['OPENBLAS_NUM_THREADS']='1'
import time,ctypes as ct
import numpy as np
from collections import Counter
from multiprocessing import Pool
def false_for_all(X,B,K,Y):
    bits=[[1 if a>0 else 0 for a in r] for r in X.tolist()]; c=[0]*6; h=0
    for b,k,m in zip(B.tolist(),K.tolist(),Y.tolist()):
        s=sum(b); q=sum(a*a for a in b); assert m>=0
        h+=m*(40*s*s+45*q-85*(2*k+1)*s+170*k*(k+1))
        for x in range(6): f=sum(p*r for p,r in zip(b,bits[x]))-k; c[x]+=m*f*(f-1)
    return 8*sum(c)-3*max(c)>h          # 8-v_x>=0 has the sum 3, so sum c_x v_x >= 8 sum c - 3 max c
D=None; E2=170*(4/17*np.ones((18,18))+(1/2-4/17)*np.eye(18))
def separate(bits,v,m=60):
    "inequalities with b_18=0 that v violates (b_18=0 is no restriction, because sum B_l = 9)"
    global D
    if D is None: D=ct.CDLL(os.path.abspath('closest.'+('dll' if os.name=='nt' else 'so'))); D.enumerate.argtypes=[ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_double,ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_longlong,ct.c_void_p]
    X=np.c_[bits[:,:17],-np.ones(6)]; M=np.zeros((18,18)); M[:17,:17]=E2[:17,:17]; M[:17,17]=M[17,:17]=-85.; M[17,17]=170.; M-=(X.T*v)@X; R=(170-v.sum())/4
    w=np.linalg.eigvalsh(M)[0]; d=2e-3 if w>-1e-9 else -w+.05; M+=d*np.eye(18); t=np.zeros(18); t[17]=.5; O=np.zeros((m,18),np.int32); V=np.zeros(m); nd=ct.c_longlong(0)
    r=D.enumerate(18,M.ctypes.data,t.ctypes.data,R+(0 if w>-1e-9 else d*12),O.ctypes.data,V.ctypes.data,m,200000,ct.byref(nd)); r=max(r,0)
    O=O[:r].astype(np.int64); B=np.c_[O[:,:17],np.zeros(r,np.int64)]; K=O[:,17]; s=B.sum(1); q=(B*B).sum(1); H=40*s*s+45*q-(2*K+1)*85*s+170*K*(K+1); F=B@bits.T-K[:,None]; T=F*(F-1); w=T@v>H+1e-6
    return B[w],K[w],T[w],H[w]
def search(X):
    from scipy.optimize import linprog
    bits=(X>0)*1; T=np.zeros((0,6)); H=np.zeros(0); B=np.zeros((0,18),np.int64); K=np.zeros(0,np.int64); v=np.full(6,7.5)
    for _ in range(300):
        b,k,t,h=separate(bits,v)
        if not len(k): return None
        B=np.r_[B,b];K=np.r_[K,k];T=np.r_[T,t];H=np.r_[H,h]; q=linprog([0]*6+[1],A_ub=np.c_[T,-np.ones(len(H))],b_ub=H,A_eq=[[1]*6+[0]],b_eq=[45],bounds=[(5,8)]*6+[(0,None)],method='highs'); v=q.x[:6]
        if q.fun>1e-6:
            for M in (10,100,10**4,10**6,10**9):
                Y=np.rint(-q.ineqlin.marginals*M).astype(np.int64); w=Y>0
                if w.any() and false_for_all(X,B[w],K[w],Y[w]): return B[w],K[w],Y[w]
            return None
if __name__=='__main__':
    t0=time.time(); X=np.load('sixsets.npy').astype(np.int64); assert X.shape==(11973,6,18) and (abs(X)==1).all() and (X.sum(2)==0).all()
    if len(sys.argv)>1:
        with Pool(int(sys.argv[1])) as p: r=p.map(search,list(X),chunksize=16)
        n=[len(a[1]) if a else 0 for a in r]; r=[a for a in r if a]; np.savez_compressed('sitecert.npz',n=np.array(n,np.int8),B=np.concatenate([a[0] for a in r]).astype(np.int16),K=np.concatenate([a[1] for a in r]).astype(np.int16),Y=np.concatenate([a[2] for a in r]))
    Z=np.load('sitecert.npz'); n=Z['n'].astype(int); e=np.r_[0,np.cumsum(n)]; B,K,Y=Z['B'],Z['K'],Z['Y']; assert len(n)==len(X) and e[-1]==len(K)
    for x in range(len(X)):
        if n[x]: assert false_for_all(X[x],B[e[x]:e[x+1]],K[e[x]:e[x+1]],Y[e[x]:e[x+1]]),x
    print('sets',len(X),'excluded',int((n>0).sum()),'left',int((n==0).sum())); print('number of inequalities in an exclusion:',dict(sorted(Counter(n[n>0].tolist()).items())),' largest |b|',int(abs(B).max()))
    c=[(int((g[np.triu_indices(6,1)]==2).sum())) for g in X@X.transpose(0,2,1)]; a=Counter(c); l=Counter(x for x,m in zip(c,n) if m==0); print('pairs with product 2:'); [print('  %d: %5d sets, %5d left'%(q,a[q],l[q])) for q in sorted(a)]
    print('seconds %.0f'%(time.time()-t0),file=sys.stderr)
