"""Certificates that no law with exactly 29 patterns contains the known patterns K (doubled weights kw, unit 1/340) of a type.
Unknown: doubled weights v_z and numbers g_z=0,1 (g_z=1 if z is used) for every possible other pattern z.  Every row is a linear form with integer bounds.
The solver works with floating-point numbers and only proposes multipliers.  A certificate is a tree: ('L',[(row,multiplier),...]) at the ends and
('B',row,k,left,right) for "form <= k" and "form >= k+1".  In fact one step is always enough.  reader29.py checks the certificates."""
import sys,pickle,time,zlib,numpy as np
from math import ceil
from fractions import Fraction as Fr
from collections import Counter
from multiprocessing import Pool
from scipy.optimize._highspy import _core as hc
from pairsearch import BASE
_b=(((np.arange(2**18)[:,None]>>np.arange(18))&1)*2-1).astype(np.int8); ALL=_b[_b.sum(1)==0].astype(np.int64); del _b
def cands(K,kw):
    """possible other patterns, exact: orthogonal to the kernel of R, no pattern +-x, no x with W(x,z)>0 and nothing left in (e)"""
    R=BASE-(K.T*kw)@K; E,U=np.linalg.eigh(R.astype(float)); N=U[:,abs(E)<1e-6]; Q=N@N.T; z=ALL
    for c in Q.T:
        for D in list(range(1,61))+[72,84,120,168,240,360,420,840,2520]:
            y=np.rint(c/max(1e-12,np.abs(c).max())*D).astype(np.int64)
            if (R@y==0).all(): z=z[z@y==0]; break
    q=z@K.T; s=160-(((K@K.T)**2-4)//32)@kw; W=(q*q-4)//32
    return z[(np.abs(q)<18).all(1)&~((W>0)&(s==0)).any(1)]
INF=10**15
def rows(K,kw,z):
    R=BASE-(K.T*kw)@K; n=len(z); L=340-int(kw.sum()); q=z@K.T; W=(q*q-4)//32; u=(q+2)//4; s=160-(((K@K.T)**2-4)//32)@kw; nr=29-len(K); Q=np.linalg.pinv(R.astype(float),rcond=1e-9,hermitian=True); C=K.T@K; M=-(kw@K)      # the missing patterns have sum v z = M, because the law is balanced
    ub=[]
    for t in range(n):
        b=Fr(16)
        for x in range(len(K)):
            if W[t,x]>0: b=min(b,Fr(int(s[x]),int(W[t,x])))
            if 5+u[t,x]>0: b=min(b,Fr(180-int(kw[x])*int(5+u[t,x]),int(5+u[t,x])))
        y=np.rint(24*(Q@z[t])/np.abs(Q@z[t]).max()).astype(np.int64); d=int(y@z[t])**2
        if d: b=min(b,Fr(int(y@R@y),d))
        ub.append(b)
    A=[];lo=[];hi=[];o=np.zeros(n,np.int64)
    def add(a,b,l,h): A.append(np.r_[a,b]); lo.append(int(l)); hi.append(int(h))
    for a in range(18):
        for b in range(a): add(z[:,a]*z[:,b],o,R[a,b],R[a,b])
    add(o+1,o,L,L)
    for a in range(18): add(z[:,a],o,M[a],M[a])
    for t in range(n):
        a=o.copy();b=o.copy();a[t]=ub[t].denominator;b[t]=-ub[t].numerator; add(a,b,-INF,0)
    add(o,o+1,nr,nr); core=len(A); FF=[]
    def need(c,w4):               # patterns in the class c have total weight w4/4: at least so many patterns
        m=max([ub[t] for t in np.flatnonzero(c)],default=Fr(0)); return 99 if m==0 and w4>0 else ceil(Fr(int(w4),4)/m) if m else 0
    for a in range(18):
        for s1 in (1,-1): c=z[:,a]==s1; k=int((K[:,a]==s1).sum()); add(o,c.astype(np.int64),max(13-k,need(c,2*L+2*s1*M[a])),16-k)
    for a in range(18):
        for b in range(a):
            for s1 in (1,-1):
                for s2 in (1,-1): c=(z[:,a]==s1)&(z[:,b]==s2); k=int(((K[:,a]==s1)&(K[:,b]==s2)).sum()); add(o,c.astype(np.int64),max(6-k,need(c,L+s1*M[a]+s2*M[b]+s1*s2*R[a,b])),11-k)
            add(o,z[:,a]*z[:,b],-5-C[a,b],5-C[a,b])
    return np.array(A),lo,hi,core,ub
class Solver:
    def __init__(s,K,kw,z):
        s.A,s.lo,s.hi,s.core,s.ub=rows(K,kw,z); s.n=n=len(z); s.f=np.abs(s.A).max(1).astype(float); s.f[s.f==0]=1; s.h=hc._Highs(); s.h.setOptionValue('output_flag',False); s.h.setOptionValue('threads',1); s.h.setOptionValue('presolve','off'); s.h.setOptionValue('solver','simplex')
        s.h.addVars(2*n,np.zeros(2*n),np.r_[[float(b) for b in s.ub],np.ones(n)]); s.used=[]; s.nodes=0; s.deep=0; s.bad=0; s.lps=0
        for r in range(s.core): s.put(r)
        s.blo=[0]*(2*n); s.bhi=[b for b in s.ub]+[1]*n
    def put(s,r):
        a=s.A[r]/s.f[r]; k=np.flatnonzero(a); s.h.addRow(max(s.lo[r]/s.f[r],-hc.kHighsInf if s.lo[r]<=-INF else -1e30),s.hi[r]/s.f[r],len(k),k.astype(np.int32),a[k]); s.used.append(r)
    def solve(s):
        while True:
            s.lps+=1; s.h.run(); st=s.h.getModelStatus()
            if st not in (hc.HighsModelStatus.kInfeasible,hc.HighsModelStatus.kOptimal): s.h.clearSolver(); s.h.run(); st=s.h.getModelStatus()
            if st not in (hc.HighsModelStatus.kInfeasible,hc.HighsModelStatus.kOptimal): s.h.clearSolver(); s.h.setOptionValue('simplex_strategy',4); s.h.run(); st=s.h.getModelStatus(); s.h.setOptionValue('simplex_strategy',1)
            if st==hc.HighsModelStatus.kInfeasible: return None
            if st!=hc.HighsModelStatus.kOptimal: raise RuntimeError(str(st))
            x=np.array(s.h.getSolution().col_value); v=s.A[s.core:]@x; l=np.array(s.lo[s.core:]); h=np.array(s.hi[s.core:]); b=np.maximum(v-h,l-v); a=[r for r in np.argsort(-b)[:40] if b[r]>1e-6]
            if not a: return x
            for r in a: s.put(s.core+int(r))
    def row(s,r,l,h):
        s.lo[r],s.hi[r]=l,h; i=s.used.index(r); s.h.changeRowBounds(i,l/s.f[r],h/s.f[r])
    def col(s,j,l,h): s.blo[j],s.bhi[j]=l,h; s.h.changeColBounds(j,float(l),float(h))
    def proof(s):
        ray=s.h.getDualRay(); y=None
        for w in ray if isinstance(ray,tuple) else (ray,):
            if hasattr(w,'__len__') and len(w)==len(s.used): y=np.array(w,float)
        if y is None: return False
        lam=y/s.f[s.used]; lam/=np.abs(lam).max(); k=np.flatnonzero(np.abs(lam)>1e-12)
        for S in (100,1e4,1e7,1e11,1e14):
            m=[(s.used[i],int(round(lam[i]*S))) for i in k]; m=[(r,c) for r,c in m if c]
            if not m: continue
            a=np.array([c for r,c in m],dtype=object)@s.A[[r for r,c in m]].astype(object)
            for sg in (1,-1):
                if any((s.lo[r] if sg*c>0 else s.hi[r])<=-INF for r,c in m): continue
                low=sum(sg*c*(s.lo[r] if sg*c>0 else s.hi[r]) for r,c in m); top=sum(sg*t*(s.bhi[j] if sg*t>0 else s.blo[j]) for j,t in enumerate(a) if t)
                if top<low: s.end=('L',[(s.N[r],sg*c) for r,c in m]); return True
        return False
    def go(s,lim,depth=0):
        s.nodes+=1; s.deep=max(s.deep,depth)
        if s.nodes>lim: return None
        x=s.solve()
        if x is None:
            if s.proof(): return s.end
            s.h.clearSolver(); s.h.run()
            if s.h.getModelStatus()==hc.HighsModelStatus.kInfeasible and s.proof(): return s.end
            s.bad+=1; return None
        v=s.A[s.core:]@x; d=np.abs(v-np.rint(v)); r=int(np.argmax(d))
        if d[r]>.02:
            r+=s.core; k=int(np.floor(v[r-s.core])); l,h=s.lo[r],s.hi[r]
            if r not in s.used: s.put(r)
            o=[None,None]
            for i in ((1,0) if v[r-s.core]-k>.5 else (0,1)):
                a,b=((l,k),(k+1,h))[i]; s.row(r,a,b); o[i]=s.go(lim,depth+1); s.row(r,l,h)
                if o[i] is None: return None
            return ('B',s.N[r],k,o[0],o[1])
        g=x[s.n:]; fr=np.minimum(g,1-g); j=int(np.argmax(fr))
        if fr[j]<1e-6: s.bad+=1; s.point=x; return None
        t=j; j+=s.n; l,h=s.blo[j],s.bhi[j]; o=[None,None]
        for a in (1,0):
            s.col(j,a,a); o[a]=s.go(lim,depth+1); s.col(j,l,h)
            if o[a] is None: return None
        return ('B',('g',t),0,o[0],o[1])
def names(n):
    N=[('e',a,b) for a in range(18) for b in range(a)]+[('t',)]+[('m',a) for a in range(18)]+[('v',t) for t in range(n)]+[('n',)]+[('s',a,s) for a in range(18) for s in (1,-1)]
    for a in range(18):
        for b in range(a): N+=[('p',a,b,s,t) for s in (1,-1) for t in (1,-1)]+[('c',a,b)]
    return N
def bits(M): return [int(x) for x in (np.asarray(M)==1).astype(np.int64)@(1<<np.arange(18))]
def quad(K,kw,z):         # the vectors y used for the bounds, as in fifth.rows
    R=BASE-(K.T*kw)@K; Q=np.linalg.pinv(R.astype(float),rcond=1e-9,hermitian=True); return np.array([np.rint(24*(Q@t)/np.abs(Q@t).max()) for t in z],dtype=np.int8)
def f(a):
    j,t,lim=a; t0=time.time(); A=np.array(t,dtype=np.int64); K,kw=A[:,1:],A[:,0]; z=cands(K,kw)
    if len(z)==0: return j,(bits(K),kw.tolist(),[],None,('0',)),[0,0,0],0.
    s=Solver(K,kw,z); s.N=names(len(z)); r=s.go(lim); y=quad(K,kw,z)
    return j,(bits(K),kw.tolist(),bits(z),zlib.compress(y.tobytes(),9),r),[s.nodes,s.deep,s.bad],time.time()-t0
if __name__=='__main__':            # certify29.py processes types file, certificates file
    T=pickle.load(open(sys.argv[2],'rb')); t0=time.time(); o={}; bad=[]; cnt=Counter()
    with Pool(int(sys.argv[1])) as p:
        for j,c,st,t in p.imap_unordered(f,[(j,T[j],1) for j in range(len(T))],chunksize=4):
            cnt[len(c[0]),'proof' if c[4] is not None else 'open']+=1
            if c[4] is None: bad.append(j)
            else: o[j]=c
            if (len(o)+len(bad))%2000==0: print(len(o),len(bad),'%.0f s'%(time.time()-t0),flush=True)
    print('types',len(T),'proved',len(o),'open',sorted(bad),dict(cnt),'%.0f s'%(time.time()-t0)); pickle.dump((o,sorted(bad)),open(sys.argv[3],'wb'))
