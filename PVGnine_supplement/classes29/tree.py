"""Case tree with certificates for a set of ten classes in five splits (every split exactly two).  Weights are counted in units 1/20 of v: v=8 is 160.
Node: chosen classes with lower bounds, caps n_p for some splits, total cap.  Every leaf carries (Q,mu,nu) in whole numbers; leafcheck evaluates it exactly."""
import numpy as np,time,sys,pickle
from fractions import Fraction as Fr
from filt8 import *
from scipy.sparse import csr_matrix,hstack,identity
ALL=np.r_[np.array([np.r_[a,y] for a in A for y in Y]),C].astype(np.int64)  # splits 0..3 = {1,2,k}, 4..9 = the others; class = 924*split+y
SPL=np.arange(9240)//924; zz=z.astype(np.int64); M4=20*(180*np.eye(18,dtype=np.int64)-10-5*zz.T@zz)   # in units of 1/20
RA=np.array([ALL[:,i]*ALL[:,j]*(1 if i==j else 2) for i,j in zip(*iu)]).astype(np.int8); WZ=W(ALL@zz.T).sum(1)
def bounds(two,ch):
    """two: dict split->(x,x') both classes, weights 140..160 (150 if exact); ch: chosen classes {class: lower bound}.  upper bounds in units 1/20: 10 v+sum of W v'<=80, i.e. U=160-(20*5*WZ+sum L W)/10 with L in units 1/20"""
    s=100*WZ.copy()
    L={}
    for p,(a,b,w) in two.items(): L[a]=L[b]=w
    L.update(ch)
    for c,w in L.items():
        if any(c in (a,b) and w1!=150 for a,b,w1 in two.values()): continue
        t=W(ALL@ALL[c]); t[c]=0; s=s+w*t
    U=160-s/10.
    for a,b,w in two.values():    # weights v, 300-v with v in [w,300-w]: least value of v W+(300-v) W'
        if w!=150: t,r=W(ALL@ALL[a]),W(ALL@ALL[b]); t[a]=r[b]=0; s=s+w*np.maximum(t,r)+(300-w)*np.minimum(t,r); 
    U=160-s/10.
    for a,b,w in two.values(): U[a]=min(U[a],300-w); U[b]=min(U[b],300-w)
    return U,s,L    # exact: U=(1600-s)/10
def kernel(two,exact=None):
    """integer basis of the kernel of M-sum v xx^T (v=150/20 for the classes of two); all entries small"""
    import sympy
    H=M4.copy()
    for a,b,w in two.values(): 
        for c in (a,b): 
            if w==150: H=H-150*np.outer(ALL[c],ALL[c])
    N=sympy.Matrix((H//10).tolist()).nullspace(); out=[]
    for v in N:
        l=1
        for t in v: l=sympy.ilcm(l,t.q)
        w=[int(t*l) for t in v]; g=0
        for t in w: g=int(np.gcd(g,t))
        out.append([t//g for t in w])
    K=np.array(out,dtype=np.int64); assert (H@K.T==0).all(); return K
def sites(K):
    """a set of sites on which every vector orthogonal to K is determined"""
    r=[]; 
    for i in range(18):
        t=r+[i]; o=[j for j in range(18) if j not in t]
        if np.linalg.matrix_rank(K[:,o])==len(K): r=t
    return r
def leaf(two,ch,caps,total,K,hi={},obj=None):
    """linear program with the smallest total deviation from the equations; the ten fixed classes are subtracted; only classes orthogonal to the kernel K"""
    U,s,L=bounds(two,ch)
    for a,h in hi.items(): U[a]=min(U[a],float(h))
    if any(U[c]<w for c,w in L.items()): return 'bound',None
    act=(s<1600)&(ALL@K.T==0).all(1)&(U>0); H=M4.copy()
    for p,(a,b,w) in two.items():
        act[p*924:p*924+924]=False
        if w!=150: act[[a,b]]=True; continue
        for c in (a,b): H=H-150*np.outer(ALL[c],ALL[c])
    for p in {int(SPL[c]) for c in ch}:
        mine=[c for c in ch if SPL[c]==p]
        if p in caps and len(mine)==caps[p]: act[p*924:p*924+924]=False; act[mine]=True
    if any(not act[c] for c in ch): return 'bound',None
    c=np.flatnonzero(act); lo=np.array([L.get(int(x),0) for x in c],float); un=np.array([int(x) not in L for x in c]); rowsA=[];cap=[]
    for p,n in caps.items(): rowsA.append(un*(SPL[c]==p)/U[c]); cap.append(n-sum(SPL[x]==p for x in ch))
    if total is not None: rowsA.append(un/U[c]); cap.append(total-len(ch))
    S=sites(K); E=[(i,j) for i in S for j in S if i<j]+[(S[0],S[0])]; m=len(E); k=len(rowsA); n=len(c); I=[i for i,j in E]; J=[j for i,j in E]
    AE=(ALL[c][:,I]*ALL[c][:,J]).T.astype(float); b=H[I,J].astype(float)
    if obj is not None:
        pre=(c,lo,U,AE,b,np.array(rowsA),np.array(cap,float),E); D=10**6; out={}
        for x in obj:
            ix_=np.flatnonzero(c==x)
            if len(ix_)==0: continue
            o=np.zeros(n); o[ix_[0]]=-1; r=linprog(o,A_eq=AE,b_eq=b,A_ub=pre[5],b_ub=pre[6],bounds=np.c_[lo,U[c]],method='highs')
            if r.status!=0: continue
            out[x]=-r.fun,form(E,np.round(-r.eqlin.marginals*D).astype(np.int64),np.maximum(np.round(-r.ineqlin.marginals*D).astype(np.int64),0),K,D)
        return 'max',out
    r=linprog(np.r_[np.zeros(n),np.ones(2*m)],A_eq=np.c_[AE,np.eye(m),-np.eye(m)],b_eq=b,A_ub=np.c_[np.array(rowsA),np.zeros((k,2*m))],b_ub=np.array(cap,float),bounds=np.r_[np.c_[lo,U[c]],np.c_[np.zeros(2*m),np.full(2*m,np.inf)]],method='highs')
    if r.status!=0: return 'lp%d'%r.status,None
    if r.fun<1e-3: return 'open',(c,r.x[:n],U,L,un)
    D=10**6; y=np.round(-r.eqlin.marginals*D).astype(np.int64); mu=np.maximum(np.round(-r.ineqlin.marginals*D).astype(np.int64),0)
    Q,mu=form(E,y,mu,K); return 'closed',(Q,mu,r.fun)
def form(E,y,mu,K,D=0):
    """matrix 2Q in whole numbers: sum y_e x_i x_j + lam sum_k (k.x)^2, and 2mu"""
    Q=np.zeros((18,18),np.int64)
    for (i,j),t in zip(E,y):
        if i==j: Q[i,i]+=2*t
        else: Q[i,j]+=t; Q[j,i]+=t
    lam=int(abs(y).sum()+mu.sum())+1+D; return Q+2*lam*(K.T@K),2*mu
def value(two,ch,caps,total,Q,mu,hi={},obj=None):
    """exact lower bound (a Fraction) of <Q,sum v xx^T-M>+sum mu(count-cap) over all weights allowed at the node; positive => no solution"""
    U,s,L=bounds(two,ch); q=((ALL@Q)*ALL).sum(1)
    if obj is not None: q[obj]-=2*10**6   # then the value is a lower bound of -2*10^6*v(obj)
    assert int(abs(Q).max())<2**50; tot=-sum(int(Q[i,j])*int(M4[i,j]) for i in range(18) for j in range(18)); keys=list(caps)
    full={p for p in caps if sum(SPL[c]==p for c in ch)==caps[p]}; cnt=np.array([sum(SPL[c]==p for c in ch) for p in range(10)]); con=np.zeros(9240,np.int64)+int(mu[len(keys)])
    for p,m in zip(keys,mu): con[SPL==p]+=int(m); tot-=int(m)*(caps[p]-int(cnt[p]))
    tot-=int(mu[len(keys)])*(total-len(ch)); tot=Fr(tot); dead=(s>=1600); 
    for p in range(10):
        if p in two or p in full: dead[SPL==p]=True
    for c,w in L.items():
        u=Fr(1600-int(s[c]),10); u=min(u,hi.get(c,u)); g=int(q[c]); dead[c]=True
        if SPL[c] in two: u=min(u,300-w)
        tot+=min(g*w,g*u) if w!=150 or SPL[c] not in two else g*150
    for c in np.flatnonzero(~dead&(q<0)):   # v (q+con/u) on [0,u]: smallest value min(0,u q+con)
        c=int(c); u=Fr(1600-int(s[c]),10); u=min(u,hi.get(c,u)); tot+=min(0,u*int(q[c])+int(con[c]))
    return tot
