"""Exact version of the step to ten classes.  For every type of eight classes that passes the test with the balanced vectors:
 every class of the six other splits is excluded for one of three reasons (whole numbers only): stuff>10 (then v<7); k.x!=0 for a kernel vector k of the rest R;
 7(k.x)^2>k^T R k for a vector k.  Every pair x,x' of one split with |x.x'|=2 that is left is excluded by a vector k with v(k.x)^2+(15-v)(k.x')^2>k^T R k for v=7 and v=8, or it is kept.
 Then the certificates for the types of ten classes."""
import numpy as np,time,sys,pickle
from tree import *
def R2(X): return 360*np.eye(18,dtype=np.int64)-20-10*z.T.astype(np.int64)@z-15*X.T@X    # 2R
def kern(H):
    import sympy
    out=[]
    for v in sympy.Matrix(H.tolist()).nullspace():
        l=1
        for t in v: l=sympy.ilcm(l,t.q)
        out.append([int(t*l) for t in v])
    return np.array(out,dtype=np.int64)
def one(q):
    X=X8(q).astype(np.int64); H=R2(X); Cc=C.astype(np.int64); stuff=10*W(Cc@z.T).sum(1)+15*W(Cc@X.T).sum(1); K=kern(H); assert (H@K.T==0).all(); st=np.zeros(6,int)
    left=(stuff<=20); st[0]=(~left).sum(); r=left&(Cc@K.T!=0).any(1); st[1]=r.sum(); left&=~r
    Rp=np.linalg.pinv(H/2.); idx=np.flatnonzero(left); t=((Cc[idx]@Rp)*Cc[idx]).sum(1); keep=[]
    for c,tt in zip(idx,t):
        if tt>1/7+1e-9:
            k=np.round(Rp@Cc[c]*10**5).astype(np.int64); assert 14*int(k@Cc[c])**2>int(k@H@k); st[2]+=1
        else: keep.append(int(c))
    pairs=[]
    for a in range(len(keep)):
        for b in range(a):
            x,y=Cc[keep[a]],Cc[keep[b]]
            if keep[a]//924!=keep[b]//924 or abs(int(x@y))!=2: continue
            g=lambda v: np.linalg.eigh(H/2.-v*np.outer(x,x)-(15-v)*np.outer(y,y)); lo,hi=7.,8.; ok=False
            for _ in range(60):
                v=(lo+hi)/2; e,V=g(v); w=V[:,0]
                if e[0]>-1e-6: break
                k=np.round(w*10**5).astype(np.int64); kx,ky,kk=int(k@x)**2,int(k@y)**2,int(k@H@k)
                if 2*(7*kx+8*ky)>kk and 2*(8*kx+7*ky)>kk: ok=True; break
                # the smallest eigenvalue decreases with v if kx>ky
                if kx>ky: hi=v
                else: lo=v
            if ok: st[3]+=1
            else: pairs.append((keep[a]//924,keep[a],keep[b])); st[4]+=1
    st[5]=len(keep); return st,pairs
if __name__=='__main__':
    t0=time.time(); s=np.load('filt8.npy'); D={tuple(int(a) for a in q):{(l[0],l[1],l[2]) for l in L} for q,L in pickle.load(open('fifth.pkl','rb'))}
    with ProcessPoolExecutor(int(sys.argv[1])) as ex: r=list(ex.map(one,s,chunksize=20))
    print('types',len(s),'classes excluded by stuff, kernel, witness; pairs excluded, kept; classes kept',sum(x[0] for x in r).tolist(),'%.0f s'%(time.time()-t0)); print('kept pairs as before',all({p for p in x[1]}==D.get(tuple(int(a) for a in q),set()) for q,x in zip(s,r)))
