"""Search for symmetric laws with 29 classes in which every discard is confirmed with integers.
Rounded arithmetic only proposes certificates; whatever cannot be refuted is kept.
  python search29.py rows  a b c procs [stride]   patterns on c cycles from those on c-1 cycles  (pos_a_b_c.pkl)
  python search29.py sites a b c procs [stride]   adds the 18-3c fixed sites"""
import ctypes,itertools,os,time,sys,pickle
import numpy as np
from multiprocessing import Pool
from collections import Counter
from scipy.optimize import linprog
I=ctypes.c_int; li=ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'search29.dll' if os.name=='nt' else 'search29.so')); p1=np.ctypeslib.ndpointer(np.int8,flags='C'); pi=np.ctypeslib.ndpointer(np.int32,flags='C'); pd=np.ctypeslib.ndpointer(np.float64,flags='C'); li.nextw.argtypes=[p1,I,I,I,I,pi,p1,I,pd,pd]
SG=np.array([1,-1,1,-1,1,-1,1,-1]); T=np.zeros((8,8,3),int)
for e in range(8):
    for p in range(8):
        for k in range(3): T[e,p,k]=SG[e]*SG[p]*((-1+4*(((e-p)*2)%3==k)) if e<6 and p<6 else 3 if e>5 and p>5 else 1)
W=np.append(np.exp(1j*np.pi/3*np.arange(6)),[0,0]); CS=np.array([1,-1,1,-1,1,-1,3,-3])
li.canon.argtypes=[p1,I,I,I,pi]
def canon(E,a): b=np.zeros(E.shape[1],np.int32); li.canon(np.ascontiguousarray(E,np.int8),E.shape[0],a,E.shape[1]-a,b); return tuple(b.tolist())
def system(F,a):
    "stack of patterns n x r x (a+b): equations for M_j/3 (orbits) and f (fixed)"
    n,r,w=F.shape; one=np.r_[np.full(a,3.),np.ones(w-a)]; A=[np.broadcast_to(one,(n,w))]; h=[170.]
    for i in range(r): A.append(np.where(np.arange(w)<a,(F[:,i]>5)*3.,1.)); h.append(35.)
    for i,l in itertools.combinations(range(r),2):
        t=T[F[:,l],F[:,i]].astype(float); s=SG[F[:,l]]*SG[F[:,i]]
        for k in range(3): A.append(np.where(np.arange(w)<a,t[:,:,k],s)); h.append(-10.)
    return np.stack(A,1),np.array(h)
def nxtw(E,k,a,b,lo,hi):
    "all further rows with k constant orbits that pass the conditions on C, up to a cube root of unity"
    g=np.array([4*int((e[:a]>5).sum())-a+b for e in E]+[4*k-a+b],np.int32); P=np.ascontiguousarray(E,np.int8); cap=1<<14
    while True:
        out=np.zeros((cap,a+b),np.int8); n=li.nextw(P,len(E),a,b,k,g,out,cap,lo,hi)
        if n<=cap: return out[:n]
        cap=n
Q=1<<20; BIG=float(1<<46)      # multipliers below 2^46 keep all sums below 2^63: |A|<=3, |h|<=170, fewer than 200 equations, at most 24 unknown numbers
def small(y):
    "proposed multipliers are finite and small enough for 64-bit integers; otherwise nothing is discarded"
    ok=bool(np.isfinite(y).all()) and float(np.abs(y).max())<BIG
    if not ok: print('large multipliers, case kept',file=sys.stderr,flush=True)
    return ok
def refuted(A,h,y):
    "integers: y.h > 8*sum of the positive parts of y^T A, so A x = h has no solution with 0<=x<=8"
    return (y*h).sum(-1)>8*np.maximum(0,np.einsum('...i,...ij->...j',y,A)).sum(-1)
def linear(A,h):
    "stack of systems; False where the residual of the least-squares solution is a certificate"
    z=np.linalg.pinv(A,rcond=1e-9)@h; r=h-(A@z[:,:,None])[:,:,0]; m=np.abs(r).max(1); ok=m<1e-6
    i=np.nonzero(~ok)[0]; y=r[i]/m[i,None]*Q
    if len(i) and not small(y): return np.ones(len(ok),bool)
    y=np.rint(y).astype(np.int64); ok[i]=~refuted(A[i].astype(np.int64),h.astype(np.int64),y); return ok
def lpkeep(A,h):
    m,n=A.shape; r=linprog(np.r_[-h,np.full(n,8.)],A_ub=np.hstack([A.T,-np.eye(n)]),b_ub=np.zeros(n),bounds=[(-1,1)]*m+[(0,None)]*n,method='highs')
    if r.status!=0 or -r.fun<1e-6 or not small(r.x[:m]*Q): return True
    return not refuted(A.astype(np.int64),h.astype(np.int64),np.rint(r.x[:m]*Q).astype(np.int64))
ZR=np.array([1,1,0,-1,-1,0,0,0]); ZW=np.array([0,1,1,0,-1,-1,0,0])                        # zeta^e = ZR + ZW*omega
QS=np.arange(1,6001)
def positive(A,h):
    """False if an integer vector y has y.h >= 8*(sum of the positive parts of y^T A) and an entry of y^T A is negative:
    then A x = h has no solution with 0<x<=8.  Everything else is kept."""
    m,n=A.shape; r=linprog(np.r_[np.zeros(n),-1],A_eq=np.hstack([A,np.zeros((m,1))]),b_eq=h,A_ub=np.hstack([-np.eye(n),np.ones((n,1))]),b_ub=np.zeros(n),bounds=[(None,8)]*n+[(None,None)],method='highs')
    if r.status!=0 or -r.fun>1e-7: return True
    y=r.eqlin.marginals; Ai=A.astype(np.int64); f=h.astype(np.int64)
    if not small(y*QS[-1]): return True
    for s in (1,-1):
        for q in QS[np.argsort(np.abs(s*y*QS[:,None]-np.rint(s*y*QS[:,None])).max(1),kind='stable')[:6]]:
            v=np.rint(s*y*q).astype(np.int64); g=v@Ai
            if v@f>=8*np.maximum(0,g).sum() and (g<0).any(): return False
    return True
def psdkeep(F,a):
    n,r,w=F.shape; Z=W[F[:,:,:a]]; l,v=np.linalg.eigh(Z@Z.conj().transpose(0,2,1)); ok=np.ones(n,bool); i=np.nonzero(l[:,0]<5.625-1e-7)[0]
    if len(i):
        u=v[i,:,0].conj(); s=u.imag*2/np.sqrt(3); p=np.rint((u.real+s/2)*1000).astype(np.int64); s=np.rint(s*1000).astype(np.int64)      # u = p + s*omega
        c,d=ZR[F[i][:,:,:a]],ZW[F[i][:,:,:a]]; p1,s1=p[:,:,None],s[:,:,None]; x=(p1*c-s1*d).sum(1); y=(p1*d+s1*c-s1*d).sum(1)
        ok[i]=8*(x*x-x*y+y*y).sum(1)>=45*(p*p-p*s+s*s).sum(1)
    Y=CS[F].astype(np.int64); D=np.r_[np.full(a,3),np.ones(w-a,int)]; B=4*(Y*D)@Y.transpose(0,2,1)-270*np.eye(r,dtype=np.int64)+45
    l,v=np.linalg.eigh(B.astype(float)); i=np.nonzero(l[:,0]<-1e-6)[0]; u=np.rint(v[i,:,0]*1000).astype(np.int64); ok[i]&=np.einsum('ni,nij,nj->n',u,B[i],u)>=0; return ok
def ranges(E,a):
    "bounds lo<=x<=hi with exact dual certificates"
    A,h=system(E[None],a); A=A[0]; w=A.shape[1]; lo=np.zeros(w); hi=np.full(w,8.); R=1<<30; Ai=A.astype(np.int64); hh=h.astype(np.int64)
    for j in range(w):
        for sg in (1,-1):
            c=np.zeros(w); c[j]=sg; r=linprog(c,A_eq=A,b_eq=h,bounds=[(0,8)]*w,method='highs')
            if r.status!=0 or not small(r.eqlin.marginals*R): continue
            y=np.rint(r.eqlin.marginals*R).astype(np.int64); g=y@Ai; g[j]-=sg*R; b=(int(y@hh)-8*int(np.maximum(0,g).sum()))/R    # sg*x_j >= b
            if sg>0: lo[j]=max(0.,b-1e-6)
            else: hi[j]=min(8.,-b+1e-6)
    return lo,hi
def step(t):
    E,ks,a,b=t; lo,hi=ranges(E,a); D={}; bad=set(); n=[0,0,0]
    for k in ks:
        X=nxtw(E,k,a,b,lo,hi); n[0]+=len(X)
        for s in range(0,len(X),2000):
            x=X[s:s+2000]; F=np.concatenate([np.repeat(E[None],len(x),0),x[:,None]],1); F=F[psdkeep(F,a)]; n[1]+=len(F)
            if not len(F): continue
            A,h=system(F,a)
            for i in np.nonzero(linear(A,h))[0]:
                n[2]+=1; c=canon(F[i],a)
                if c in D or c in bad: continue
                if lpkeep(A[i],h) and positive(A[i],h): D[c]=F[i]
                else: bad.add(c)
    return n,D
def okC(c): return ((c%4==1)&np.isin(c,(5,1,-3)))|((c%4==3)&np.isin(c,(3,-1,-5)))
def sites(t):
    E,a,b,s=t; w=a+b; Y=CS[E]; need=-Y.sum(0); assert (need%2==s%2).all()
    if (abs(need)>s).any(): return 0,0,[]
    A,h=system(E[None],a); A=A[0]
    if s==0: return 0,0,[E]
    V=np.array(list(itertools.product((1,-1),repeat=w)),np.int64); D=np.r_[np.full(a,3),np.ones(b,int)]; K=np.where(np.arange(w)<a,Y,SG[E]); V=V[okC(V@K.T).all(1)]; n1=len(V); g=np.r_[h,np.full(len(K),-10.)]; good=[]
    for q in range(0,n1,1000):
        v=V[q:q+1000]; B=np.concatenate([np.repeat(A[None],len(v),0),v[:,None]*K[None]],1); good+=[v[i] for i in np.nonzero(linear(B,g))[0]]
    V=np.array([v for v in good if lpkeep(np.vstack([A,v*K]),g) and positive(np.vstack([A,v*K]).astype(float),g)],np.int64).reshape(-1,w); n2=len(V); out=[]; ok=okC((V*D)@V.T)
    def rec(ch,cand,rem):
        if (abs(rem)>s-len(ch)).any(): return
        if len(ch)==s:
            R=V[ch]; B=np.vstack([A]+[R*K[l] for l in range(len(K))]+[(R[i]*R[j]*D)[None] for i in range(s) for j in range(i)]).astype(float); f=np.r_[h,np.full(len(B)-len(h),-10.)]
            if linear(B[None],f)[0] and lpkeep(B,f) and positive(B,f): out.append((E,R))
            return
        for i in cand: rec(ch+[i],[j for j in cand if j>=i and ok[i,j]],rem-V[i])
    if n2: rec([],list(range(n2)),need)
    return n1,n2,out
if __name__=='__main__':
    mode=sys.argv[1]; a,b,r,np_=map(int,sys.argv[2:6]); st=int(sys.argv[6]) if len(sys.argv)>6 else 1; t0=time.time(); kk=lambda e:int((e[:a]>5).sum()); KS=[k for k in range(4) if 4*k-a+b in (-3,1,5)]
    if mode=='rows':
        L=pickle.load(open(f'pos_{a}_{b}_{r-1}.pkl','rb')) if r>2 else [np.array([[0]*(a-k)+[6]*k+[6]*b],np.int8) for k in KS]
        J=[(E,[k for k in KS if k<=min(map(kk,E)) and (k>0 or r<=4 and max(map(kk,E))==0)],a,b) for E in L][::st]; n=np.zeros(3,int); D={}      # k=0 on one cycle: k=0 on all, and four cycles
        with Pool(np_) as P:
            for i,(m,d) in enumerate(P.imap_unordered(step,J,chunksize=1)):
                n+=m; D.update(d)
                if i%200==199: print(i+1,'of',len(J),round(time.time()-t0),file=sys.stderr,flush=True)
        L=list(D.values()); print((a,b),'cycles',r,'from',len(J),'candidates',n.tolist(),'left up to symmetry',len(L),dict(Counter(tuple(kk(x) for x in e) for e in L)),round(time.time()-t0,1))
        if st==1: pickle.dump(L,open(f'pos_{a}_{b}_{r}.pkl','wb'))
    else:
        L=pickle.load(open(f'pos_{a}_{b}_{r}.pkl','rb')); s=18-3*r; J=[(E,a,b,s) for E in L][::st]
        with Pool(np_) as P: R=P.map(sites,J,chunksize=1)
        out=[y for x in R for y in x[2]]; print((a,b),'cycles',r,'fixed sites',s,'patterns',len(J),'site vectors',sum(x[0] for x in R),'left',sum(x[1] for x in R),'laws or undecided',len(out),round(time.time()-t0,1)); pickle.dump(out,open(f'poslaws_{a}_{b}_{r}.pkl','wb'))
