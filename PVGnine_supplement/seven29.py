"""Exact version for (a,b)=(7,8), four cycles, k=0.  Every linear program that is discarded has an integer certificate y:
   for the equations A x = h with 0<=x_j<=u_j we need  y.h > sum_j u_j*max(0,(y^T A)_j) , checked with integers."""
import itertools,time,sys,pickle
import numpy as np
from multiprocessing import Pool
from collections import Counter
from scipy.optimize import linprog
RE=np.array([1,0,-1,-1,0,1]); IM=np.array([0,1,1,0,-1,-1])
def refute(A,h,u):
    "True: exact certificate found.  False: the linear program has a solution (rounded numbers); such cases are kept."
    A=np.asarray(A,np.int64); h=np.asarray(h,np.int64); u=np.asarray(u,np.int64); m,n=A.shape
    # maximize y.h - u.z, z>=A^T y, z>=0, |y|<=1
    r=linprog(np.r_[-h,u],A_ub=np.hstack([A.T,-np.eye(n)]),b_ub=np.zeros(n),bounds=[(-1,1)]*m+[(0,None)]*n,method='highs'); assert r.status==0
    if -r.fun<1e-6: return False
    for q in (60,2520,10**6):
        y=np.rint(r.x[:m]*q).astype(np.int64)
        if int(y@h)>int(u@np.maximum(0,y@A)): return True
    raise SystemExit('certificate not found')
def eqs(diffs): return [np.ones(7,int)]+[R[d] for d in diffs for R in (RE,IM)]
def bad(diffs): return refute(eqs(diffs),[135]+[0]*(2*len(diffs)),[24]*7)
ALL=np.array(list(itertools.product(range(6),repeat=7)),dtype=np.int8)
def key(E): return np.stack([(E==e).sum(-1) for e in range(6)],-1)@(8**np.arange(6))
def symm(ms): return min(tuple(sorted((g*e+s)%6 for e in ms)) for s in range(6) for g in (1,-1))
def second(m): return bad([np.array(m)])
def third(r2):
    r2=np.array(r2); k=ALL[OKK[key(ALL)]&OKK[key((ALL-r2)%6)]]; ok=np.ones(len(k),bool)
    for j in range(6):
        if r2[j]==r2[j+1]: ok&=k[:,j]<=k[:,j+1]
    k=k[ok]; return len(k),[x for x in k if not bad([r2,x,(x-r2)%6])]
def fourth(a):
    r2,r3=a; X=ALL[OKK[key(ALL)]&OKK[key((ALL-r2)%6)]&OKK[key((ALL-r3)%6)]]; ok=np.ones(len(X),bool)
    for j in range(6):
        if r2[j]==r2[j+1] and r3[j]==r3[j+1]: ok&=X[:,j]<=X[:,j+1]
    X=X[ok]; return len(X),[(r2,r3,x) for x in X if not bad([r2,r3,x,(r3-r2)%6,(x-r2)%6,(x-r3)%6])]
def init(o): global OKK; OKK=o
def canon(E):
    M=np.vstack([np.zeros((1,7),int),E]).astype(int); r=len(M); best=None; S=np.array(list(itertools.product(range(6),repeat=r-1)))
    for p in itertools.permutations(range(r)):
        N=(M[list(p)]-M[p[0]])%6
        for g in (1,-1):
            c=np.sort(((g*N[1:][None]+S[:,:,None])%6*(6**np.arange(r-1))[None,:,None]).sum(1),axis=1); i=np.lexsort(c.T[::-1])[0]; t=tuple(c[i].tolist())
            if best is None or t<best: best=t
    return best
# ---------- signs, fixed classes and the six fixed sites
def norm(v): return v if next(a for a in v if a)>0 else tuple(-a for a in v)
FX=sorted({norm(v) for v in itertools.product((1,-1),repeat=10) if 3*sum(v[:4])+sum(v[4:])==0}); assert len(FX)==64
Y=np.array(FX)*np.array([3]*4+[1]*6); PR=[(i,j) for i in range(10) for j in range(i+1,10)]
SG={k:[v for v in itertools.product((1,-1),repeat=6) if sum(v)==k] for k in (-4,-2,0,2,4)}
AF=np.array([Y[:,i]*Y[:,j] for i,j in PR]+[np.ones(64,int)]); H=[-90 if j<4 else -30 if i<4 else -10 for i,j in PR]+[35]
def final(a):
    "branch over the sign vectors of the seven orbits on the six fixed sites"
    E,fl=a; t=(1-2*(E%2))*np.array(fl)[:,None]; ch=[SG[-int(t[:,j].sum())] for j in range(7)]; cnt=[0,0]; left=[]
    D=[(E[i]-E[l])%6 for i,l in itertools.combinations(range(4),2)]; LM=np.array(eqs(D)); LH=[135]+[0]*12
    def node(opt):
        cnt[0]+=1; col=[];own=[]
        for j in range(7):
            for v in opt[j]: col.append(np.r_[t[:,j],v]); own.append(j)
        Z=np.array(col).T; own=np.array(own)
        A=np.vstack([np.hstack([AF,np.vstack([np.array([Z[i]*Z[j] for i,j in PR]),np.zeros((1,len(own)),int)])]),np.hstack([np.zeros((13,64),int),LM[:,own]])])
        if refute(A,H+LH,[8]*64+[24]*len(own)): cnt[1]+=1; return
        o=[j for j in range(7) if len(opt[j])>1]
        if not o: left.append((E,fl,opt)); return
        j=min(o,key=lambda j:len(opt[j])); 
        for v in opt[j]: node(opt[:j]+[[v]]+opt[j+1:])
    node(ch); return cnt,left
if __name__=='__main__':
    t0=time.time(); OKK=np.zeros(8**6,bool); MS=list(itertools.combinations_with_replacement(range(6),7))
    with Pool(int(sys.argv[1])) as P: B=P.map(second,MS,chunksize=20)
    F=[m for m,x in zip(MS,B) if not x]
    for m in F: OKK[key(np.array(m,dtype=np.int8))]=True
    R2=sorted({symm(m) for m in F}); print('two cycles:',len(MS),'rows,',len(F),'left,',len(R2),'up to symmetry',round(time.time()-t0,1),flush=True)
    with Pool(int(sys.argv[1]),initializer=init,initargs=(OKK,)) as P:
        r=P.map(third,R2,chunksize=1); T=[(np.array(a),x) for a,(n,l) in zip(R2,r) for x in l]; C=P.map(canon,[np.array(x) for x in T],chunksize=4); D=dict(zip(C,T))
        print('three cycles:',sum(n for n,l in r),'rows,',len(T),'left,',len(D),'up to symmetry',round(time.time()-t0,1),flush=True)
        # equal columns must be neighbours
        J=[]
        for a,x in D.values(): o=np.lexsort((x,a)); J.append((a[o],x[o]))
        r=P.map(fourth,J,chunksize=1); Q=[y for n,l in r for y in l]; C=P.map(canon,[np.array(y) for y in Q],chunksize=4); D4=dict(zip(C,Q))
        print('four cycles:',sum(n for n,l in r),'rows,',len(Q),'left,',len(D4),'up to symmetry',round(time.time()-t0,1),flush=True); pickle.dump(sorted(D4),open('seven29_dirs.pkl','wb'))
        J=[(np.vstack([np.zeros((1,7),int),np.array(q)]).astype(int),(1,)+f) for q in D4.values() for f in itertools.product((1,-1),repeat=3)]
        r=P.map(final,J,chunksize=1); print('signs and fixed sites:',len(J),'cases,',sum(c[0] for c,l in r),'nodes,',sum(c[1] for c,l in r),'refuted, open leaves',sum(len(l) for c,l in r),round(time.time()-t0,1),flush=True)
        pickle.dump([x for c,l in r for x in l],open('seven29_left.pkl','wb'))
