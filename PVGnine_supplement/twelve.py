"""Laws on 18 sites with exactly 29 patterns: the complete search for the twelve patterns with x_i=x_j.
  python twelve.py list 14          all 12 x 4 matrices for the four special sites, counted in two ways; the exclusions by the six sites; writes twelve_roots.npy
  python twelve.py search 14        the complete search for every matrix in twelve_roots.npy, with the check of every exclusion; writes twelve_roots.txt
  python twelve.py control          damaged logs must be rejected by the check; about ten minutes
The last argument is the number of processes.  Compile twelve.c first (the command is in its first line).
A row is one of the twelve patterns.  Its type is 16*(group)+(mask of the special sites where it differs from its value at i,j).
A column is one of the other sites, written as the set T of the rows that differ there (bit x of T is row x).
Units of 1/170: v_x <= 8.  twelve.c looks for contradictions with floating point and writes a log of integers.
The class Checker reads only this log.  It uses no result of twelve.c: it keeps its own list of the columns that are still possible
at every node of the search, builds every inequality again from the patterns, and tests every contradiction with integers."""
import numpy as np,ctypes as ct,itertools,os,sys,time
from collections import Counter
from multiprocessing import Pool
SLOW=[541,546,583]      # these three matrices take the longest and are started first
D=None; CUTM=8000; EB=np.zeros((CUTM+2,3),np.int32); CB=np.zeros((13*(CUTM+2),22),np.int32)
class Checker:
    def __init__(s,ty,start=None):
        """start: None for the whole search, or (columns, numbers r still needed, possible columns) for one part"""
        s.ty=[int(t) for t in ty]; s.g=np.array([t>>4 for t in s.ty]); m=[bin(t&15).count('1') for t in s.ty]
        assert sum(s.g)==6 and all(sum(t>>r&1 for t in s.ty)==6 for r in range(4))
        s.b6=np.array([[1-g,1-g]+[(t>>r&1)^(1-g) for r in range(4)] for t,g in zip(s.ty,s.g)]).T      # 6 x 12 actual bits
        s.dif=np.array([[0,0]+[t>>r&1 for r in range(4)] for t in s.ty]).T
        al={T for T in range(4096) if bin(T).count('1')==7}; s.st=[([],[9-a for a in m],al,[False])]; s.n=s.nx=s.nh=0; s.done=False; s.err=[]; s.cls={}; s.r0=s.st[0][1]; s.whole=start is None; s.later=[]
        for T in al: s.cls.setdefault(s.key(T),[]).append(T)
        if start: s.st=[(list(start[0]),list(start[1]),set(start[2]),[False])]; assert s.st[0][1]==[s.r0[x]-sum(T>>x&1 for T in start[0]) for x in range(12)]
    def key(s,T): return tuple(sorted((t,T>>x&1) for x,t in enumerate(s.ty)))
    def close(s,nd):
        pre,r,al,fl=nd; R=12-len(pre)
        if fl[0]: return True
        if any(a<0 or a>R for a in r): return True
        if R==0: return False
        zero=sum(1<<x for x in range(12) if r[x]==0); full=sum(1<<x for x in range(12) if r[x]==R); u=0
        for T in al:
            if not T&zero and not full&~T: u|=T
        return any(r[x]>0 and not u>>x&1 for x in range(12))
    def remove(s,T):
        al=s.st[-1][2]
        if len(s.st)==1 and s.whole: al.difference_update(s.cls[s.key(T)])
        else: al.discard(T)
    def flush(s,ne,nk):
        s.of=np.r_[0,np.cumsum(EB[:ne,2])]; E=EB[:ne].tolist(); P=np.zeros((ne,12),np.int64); L=np.zeros(ne,int)
        for i,(c,T,_) in enumerate(E):
            pre,r,al,fl=s.st[-1]
            if c==1: q=pre+[T]; P[i,:len(q)]=q; L[i]=len(q); s.remove(T); s.nx+=1
            elif c==2: s.st.append((pre+[T],[r[x]-(T>>x&1) for x in range(12)],set(al),[False])); s.n+=1
            elif c==3:
                if not s.close(s.st[-1]): s.err.append(('open',list(pre)))
                if len(s.st)>1: T=pre[-1]; s.st.pop(); s.remove(T)
                else: s.done=True
            elif c==4: P[i]=pre; L[i]=len(pre); fl[0]=True; s.nx+=1; assert len(pre)==12
            elif c==5: assert len(s.st)==1; P[i,:len(pre)]=pre; L[i]=len(pre); fl[0]=True; s.nx+=1
            elif c==9: s.later.append((list(pre),list(r),sorted(al))); fl[0]=True      # this node has to be searched as a separate part
            elif c==7:      # an integer vector y: the R columns still to come are in al and have the sum r, but R*max(y.T)<y.r
                y=CB[int(s.of[i]),10:].tolist(); R=12-len(pre); zero=sum(1<<x for x in range(12) if r[x]==0); full=sum(1<<x for x in range(12) if r[x]==R)
                if E[i][2]!=1 or CB[int(s.of[i]),0]!=7: s.err.append('vector'); continue
                m=max((sum(y[x] for x in range(12) if T>>x&1) for T in al if not T&zero and not full&~T),default=None)
                if m is None or R*m<sum(a*b for a,b in zip(y,r)): fl[0]=True; s.nh+=1
                else: s.err.append(('vector',list(pre)))
            else: s.err.append(('solution',list(pre)))
        s.cert(ne,nk,P,L); return 0
    def cert(s,ne,nk,P,L):
        cn=EB[:ne,2]; code=EB[:ne,0]; need=np.isin(code,(1,4,5))
        if (need&(cn==0)).any(): s.err.append('no certificate')
        if cn.sum()!=nk: s.err.append('count')
        ev=np.repeat(np.arange(ne),cn); C=CB[:nk].astype(np.int64); kind=C[:,0]; lam_lo=C[:,2]; lam_hi=C[:,3]; neg=lam_hi<0
        dif=(P[:,:,None]>>np.arange(12)&1); act=dif^(1-s.g)       # ne x 12 columns x 12 rows
        A=np.zeros((nk,12),np.int64); B=np.zeros(nk,np.int64); o=np.zeros(nk,bool)
        w=np.nonzero(kind==1)[0]; A[w]=s.g[None,:]==C[w,4,None]; B[w]=40; o[w]=(C[w,4]>=0)&(C[w,4]<2)
        w=np.nonzero(kind==2)[0]; o[w]=(C[w,4]>=0)&(C[w,4]<4); A[w]=s.dif[2+(C[w,4]&3)]; B[w]=45
        w=np.nonzero(kind==3)[0]; pos=C[w,10:]; j=pos.argmax(1); o[w]=(pos.sum(1)==1)&(pos.max(1)==1)&(pos.min(1)==0)&(j<L[ev[w]]); A[w]=dif[ev[w],j]; B[w]=45
        w=np.nonzero(kind==4)[0]; c6=C[w,4:10]; c12=C[w,10:]; k=C[w,1]; o[w]=~neg[w]&((c12!=0)<=(np.arange(12)<L[ev[w],None])).all(1)
        F=c6@s.b6+np.einsum('ij,ijk->ik',c12,act[ev[w]])-k[:,None]; A[w]=F*(F-1); S=c6.sum(1)+c12.sum(1); q=(c6**2).sum(1)+(c12**2).sum(1); B[w]=40*S*S+45*q-85*(2*k+1)*S+170*k*(k+1)
        w=np.nonzero((kind==5)|(kind==6))[0]
        if len(w):        # condition (e).  R columns are still to come; r[x] of them contain the row x; lo<=u<=hi with x.y=4u-2
            es,iw=np.unique(ev[w],return_inverse=True); R=12-L[es]; on=np.arange(12)<L[es,None]; r=np.array(s.r0)-(dif[es]*on[:,:,None]).sum(1)
            z=(2*act[es]-1)*on[:,:,None]; b=2*s.b6-1; e=(6+L[es,None,None]+b.T@b+np.einsum('ejx,ejy->exy',z,z))//2      # agreements of the rows x,y so far
            a,b=r[:,:,None],r[:,None,:]; tot=a+b; rr=R[:,None,None]; c0=np.maximum(0,tot-rr); c1=np.minimum(a,b); same=s.g[:,None]==s.g
            lo=np.where(same,e+rr-tot+2*c0,e+tot-2*c1); hi=np.where(same,e+rr-tot+2*c1,e+tot-2*c0); fine=((r>=0)&(r<=R[:,None])).all(1)
            assert (lo%2==0).all() and (hi%2==0).all(); lo=(lo-8)//2; hi=(hi-8)//2; W=np.where(lo>1,lo*(lo-1)//2,np.where(hi<0,hi*(hi-1)//2,0))
            W[:,np.arange(12),np.arange(12)]=10        # x.x=18, so u=5
            q=kind[w]==5; v=w[q]; j=iw[q]; x=C[v,4]; y=C[v,5]; u=C[v,1]; ok=(x>=0)&(x<12)&(y>=0)&(y<12)&(x!=y); x=x*ok; y=y*ok; o[v]=ok&fine[j]&~neg[v]&(u>=1)&(u<=lo[j,x,y]); A[v,x]=5+u; A[v,y]=5+u; B[v]=90
            q=~q; v=w[q]; j=iw[q]; x=C[v,4]; ok=(x>=0)&(x<12); x=x*ok; A[v]=C[v,10:]; o[v]=ok&fine[j]&~neg[v]&(A[v]>=0).all(1)&(A[v]<=W[j,x]).all(1); B[v]=80
        w=np.nonzero(kind==7)[0]; o[w]=code[ev[w]]==7
        if not o.all(): s.err.append(('constraint',int((~o).sum())))
        # exact arithmetic: a small entry in a condition and a multiplier with at most 13 digits are required, all sums are right modulo 2^64, and they are used only if they are known to be small
        if (np.abs(C[:,4:])>(1<<20)).any() or (np.abs(C[:,1])>(1<<24)).any() or (lam_lo<0).any() or (lam_lo>>31).any() or (np.abs(lam_hi)>5000).any(): s.err.append('size'); ok=np.zeros(ne,bool)
        else:
            V=np.c_[A,B]; lam=(lam_hi<<31)+lam_lo; st=np.r_[0,np.cumsum(cn)]
            Z=np.r_[np.zeros((1,13),np.int64),np.cumsum(V*lam[:,None],axis=0)]; T_=Z[st[1:]]-Z[st[:-1]]       # right modulo 2^64
            big=np.bincount(ev,weights=np.abs(V).max(1).astype(float)*np.abs(lam).astype(float),minlength=ne)   # no sum of the event is larger than this, up to rounding
            hard=(big>2.0**61)|(np.abs(T_)>(1<<56)).any(1); ok=8*np.minimum(T_[:,:12],0).sum(1)>T_[:,12]
            for e in np.nonzero(need&hard)[0]:
                z=[0]*13
                for t in range(st[e],st[e+1]):
                    for x in range(13): z[x]+=int(lam[t])*int(V[t,x])
                ok[e]=8*sum(min(0,a) for a in z[:12])>z[12]
        if not ok[need].all(): s.err.append(('certificate',int((~ok[need]).sum())))
FT=ct.CFUNCTYPE(ct.c_int,ct.c_int,ct.c_int)
def job(z):
    """search for one matrix; returns its number, the result of twelve.c (-2 excluded at once, 0 no solution, >0 solutions), whether the check accepts the log, exclusions, nodes, nodes for each number of columns, errors, nodes closed by a vector y"""
    global D
    i,t,start,k=(tuple(z)+(None,99))[:4]
    if D is None: D=ct.CDLL(os.path.abspath('twelve.dll')); D.tune(0,2); D.eig(1); D.run.argtypes=[ct.c_void_p,ct.c_longlong,ct.c_int,ct.c_longlong,ct.c_void_p,ct.c_void_p]; D.setlog.argtypes=[ct.c_void_p]*3; D.part.argtypes=[ct.c_void_p,ct.c_int,ct.c_void_p,ct.c_int,ct.c_void_p,ct.c_longlong,ct.c_int,ct.c_longlong,ct.c_void_p,ct.c_void_p]
    K=Checker(t,start)
    def fl(a,b):
        try: return K.flush(a,b)
        except Exception as e: K.err.append(repr(e)); return 0
    cb=FT(fl); D.setlog(EB.ctypes.data,CB.ctypes.data,ct.cast(cb,ct.c_void_p)); t=np.asarray(t,np.int32); I=np.zeros(32,np.int64); O=np.zeros((64,12),np.int32)
    if start: p=np.array(start[0],np.int32); al=np.array(start[2],np.int32); D.tune(0,len(p)+1); r=D.part(t.ctypes.data,len(p),p.ctypes.data,len(al),al.ctypes.data,10**10,20,3000,I.ctypes.data,O.ctypes.data)
    else: D.tune(0,2); D.later(k); r=D.run(t.ctypes.data,10**10,20,3000,I.ctypes.data,O.ctypes.data)
    return i,r,K.done and len(K.st)==1 and not K.err,K.nx,K.n,I[10:23].tolist(),K.err,K.nh,K.later
# ---- the matrices
TY=np.array([[t>>r&1 for r in range(4)] for t in range(16)]); PM=np.array([[sum((t>>p[r]&1)<<r for r in range(4)) for t in range(16)] for p in itertools.permutations(range(4))])
NN=np.array(list(itertools.combinations_with_replacement(range(16),6)),np.int8); PW=16**np.arange(5,-1,-1)
def code(R): return np.sort(R,axis=1)@PW
def chunk(c):
    """all pairs of groups with the column sums c and 6-c; from each class one pair, the one with the smallest number"""
    A=NN[(TY[NN].sum(1)==c).all(1)]; B=NN[(TY[NN].sum(1)==6-np.array(c)).all(1)]; cA=code(A); cB=code(B); X=16**6; al=[]
    imA=np.array([code(p[A]) for p in PM]); imB=np.array([code(p[B]) for p in PM])
    for i in range(len(A)):
        m=np.minimum(imA[:,i,None]*X+imB,imB*X+imA[:,i,None]).min(0)
        for j in np.nonzero(m==cA[i]*X+cB)[0]: al.append(np.r_[A[i],B[j]+16].astype(np.int32))
    return len(A)*len(B),al
def burnside():
    C=TY[NN].sum(1); cd=code(NN); tot=0
    for p in PM:
        im=code(p[NN]); fx=im==cd; f=Counter(map(tuple,C[fx].tolist())); tot+=sum(k*f.get(tuple(6-x for x in c),0) for c,k in f.items())
        im2=code(p[p[NN]]); B=C+TY[p[NN]].sum(1); tot+=int(((im2==cd)&(B==6).all(1)).sum())
    assert tot%48==0; return tot//48
def quick(t):
    """six sites only: excluded (with the check) or left"""
    global D
    if D is None: job((0,[0,0,0,0,0,0]+[31]*6)); D.root.argtypes=[ct.c_void_p]
    if D.root(np.asarray(t,np.int32).ctypes.data): return 0
    r=job((0,t)); assert r[1]==-2 and r[2] and r[3]==1,(t,r); return 1
def makelist(np_):
    C=list(itertools.product(range(7),repeat=4)); C.sort(key=lambda c:sum(abs(x-3) for x in c)); n=0; al=[]
    with Pool(np_) as p:
        for a,l in p.imap_unordered(chunk,C): n+=a; al+=l
        al=np.array(sorted(map(tuple,al)),np.int32); print('ordered pairs of groups',n,' classes',len(al),' different',len(set(map(tuple,al.tolist()))),' by the second count',burnside(),flush=True); assert len(al)==burnside()
        q=np.array(p.map(quick,list(al),chunksize=100))
    np.save('twelve_roots.npy',al[q==0]); print('excluded by the six sites, every exclusion checked:',int(q.sum()),' left',int((q==0).sum()))
def search(np_):
    A=np.load('twelve_roots.npy'); o=np.random.default_rng(5).permutation(len(A)); o=np.r_[SLOW,o[~np.isin(o,SLOW)]]; R=[]; t0=time.time()
    with Pool(np_) as p:
        for a in p.imap_unordered(job,[(int(i),A[i]) for i in o]):
            R.append(a)
            if len(R)%100==0 or not a[2] or a[0] in SLOW: print(len(R),'last matrix',a[0],'result',a[1],'accepted',a[2],a[6][:5],'%.0f s'%(time.time()-t0),flush=True)
    R.sort(); open('twelve_roots.txt','w').write('# types of the 12 rows; result; log accepted; exclusions; nodes closed by a vector y; nodes after the first; nodes with 0..12 columns\n'+''.join(' '.join(map(str,A[a[0]]))+f' ; {a[1]} ; {int(a[2])} ; {a[3]} ; {a[7]} ; {a[4]} ; '+' '.join(map(str,a[5]))+'\n' for a in R)); summary(R)
def summary(R):
    L=np.array([a[5] for a in R]); print('matrices',len(R),' with a solution',sum(a[1]>0 for a in R),' log accepted',sum(a[2] for a in R)); print('exclusions checked',sum(a[3] for a in R),' nodes closed by a vector y',sum(a[7] for a in R),' nodes',int(L.sum()),' nodes with 0..12 columns',L.sum(0).tolist())
def control():
    global MODE
    E_=EB; C=CB; one=[0]; F=Checker.flush; rng=np.random.default_rng(1); A=np.load('twelve_roots.npy')

    def go(name,dmg,root):
        hit=[0]
        def flush(s,ne,nk):
            hit[0]+=dmg(s,ne,nk); return F(s,ne,nk)
        Checker.flush=flush; a=job((0,A[root])); Checker.flush=F; print(f'{name:55s} root {root} damaged {hit[0]:5d} accepted {a[2]}  {a[6][:2]}')
    def none(s,ne,nk): return 0
    def pick(cond):
        def f(s,ne,nk):
            if one[0]: return 0
            w=np.nonzero(cond(ne,nk))[0]
            if len(w)==0: return 0
            one[0]=1; f.t=int(rng.choice(w)); return 1
        return f
    def dam(cond,act):
        p=pick(cond)
        def f(s,ne,nk):
            r=p(s,ne,nk)
            if r: act(p.t)
            return r
        return f
    def setc(j,g):
        def act(t): C[t,j]=g(C[t,j])
        return act
    for root in (3324,385):
        for name,d in [('nothing changed',none),
          ('one multiplier of an inequality made negative',dam(lambda e,k:(C[:k,0]==4)&(C[:k,3]>=0)&(C[:k,2]>0),lambda t:C.__setitem__((t,3),-1))),
          ('one multiplier of a column doubled',dam(lambda e,k:(C[:k,0]==3)&(C[:k,3]==0)&(C[:k,2]>1000)&(C[:k,2]<2**29),lambda t:C.__setitem__((t,2),2*C[t,2]))),
          ('one coefficient of an inequality changed',dam(lambda e,k:(C[:k,0]==4)&(C[:k,2]>10**5),lambda t:C.__setitem__((t,4),C[t,4]+3))),
          ('the bound for one product of two rows changed',dam(lambda e,k:(C[:k,0]==5)&(C[:k,2]>0),lambda t:C.__setitem__((t,1),C[t,1]+9))),
          ('one number W changed',dam(lambda e,k:(C[:k,0]==6)&(C[:k,2]>0),lambda t:C.__setitem__((t,13),C[t,13]+20))),
          ('an exclusion renamed to another column',dam(lambda e,k:E_[:e,0]==1,lambda t:E_.__setitem__((t,1),int(E_[t,1])^0b11 if bin(int(E_[t,1])&3).count('1')==1 else 4095))),
          ('one vector y changed',dam(lambda e,k:C[:k,0]==7,lambda t:C.__setitem__((t,slice(10,22)),-C[t,10:]))),
          ('one exclusion turned into a branch',dam(lambda e,k:E_[:e,0]==1,lambda t:E_.__setitem__((t,0),2)))]:
            one[0]=0; go(name,d,root)
    S={}; rng=np.random.default_rng(3)
    def evl(n):
        of=np.r_[0,np.cumsum(E_[:n,2])]; return [(int(E_[i,0]),int(E_[i,1]),C[of[i],10:].tolist() if E_[i,0]==7 else 0) for i in range(n)]
    def flush(s,ne,nk):
        if S.get('x') is not None: S['ev']+=evl(ne); return F(s,ne,nk)
        w=np.nonzero((E_[:ne-1,0]==1)&(E_[1:ne,0]==(7 if MODE else 1)))[0]; w=w[w>int(np.nonzero(E_[:ne,0]==2)[0][0])] if (E_[:ne,0]==2).any() else w; t=int(rng.choice(w)); S['x']=(t,int(E_[t,1])); a=int(E_[:t,2].sum()); d=int(E_[t,2]); C[a:nk-d]=C[a+d:nk].copy(); E_[t:ne-1]=E_[t+1:ne].copy(); S['ev']=evl(ne-1); return F(s,ne-1,nk-d)
    Checker.flush=flush
    def direct(ty,ev):
        """recursive reading: returns True if every node is closed.  Node closed: there is a row that needs a further 1 and all 7-sets containing it, compatible with the full and empty rows, are in the list of finished columns"""
        ty=[int(t) for t in ty]; sevens=[frozenset(c) for c in itertools.combinations(range(12),7)]; pos=[0]
        def cl(T): return tuple(sorted((ty[x],x in T) for x in range(12)))
        def node(need,left,done,root):
            # done: set of finished columns (or classes at the root) inherited from above
            done=set(done); ex=False
            while True:
                c,T,y=ev[pos[0]]; pos[0]+=1
                if c==3: break
                if c in(4,5): ex=True; continue
                if c==7:
                    best=max((sum(y[x] for x in U) for U in sevens if U not in done and all(need[x]>0 for x in U) and all(x in U for x in range(12) if need[x]==left)),default=None)
                    if best is None or left*best<sum(p*q for p,q in zip(y,need)): ex=True
                    else: return False
                    continue
                T=frozenset(x for x in range(12) if T>>x&1)
                if c==2:
                    if not node([need[x]-(x in T) for x in range(12)],left-1,done,False): return False
                if root: done|={U for U in sevens if cl(U)==cl(T)}
                else: done.add(T)
            if ex or min(need)<0 or max(need)>left: return True
            if left==0: return False
            ok=[U for U in sevens if U not in done and all(need[x]>0 for x in U) and all(x in U for x in range(12) if need[x]==left)]
            return any(need[x]>0 and not any(x in U for U in ok) for x in range(12))
        return node([9-bin(t&15).count('1') for t in ty],12,set(),True) and pos[0]==len(ev)
    tab={}
    for root,MODE in ((3324,1),(3324,0),(4644,1),(385,0)):       # matrix 385 has no vectors y
      if True:
        for q in range(20):
            S.clear(); a=job((0,A[root])); k=(a[2],direct(A[root],S['ev'])); tab[k]=tab.get(k,0)+1
    print('(checker, direct reading): number',tab)
if __name__=='__main__':
    a=sys.argv[1:]
    if a[0]=='list': makelist(int(a[1]))
    elif a[0]=='search': search(int(a[1]))
    else: control()
