"""Laws on 18 sites with exactly 29 classes: the complete search for the twelve classes with x_i=x_j (C_ij=-5).
  python classes.py list 14       all 12 x 4 matrices for the four special sites, counted in two ways; the exclusions by the six sites; writes classes_roots.npy
  python classes.py search 14     the search for every matrix in classes_roots.npy except the one treated in structure.py, with the check of every exclusion; appends to classes_done.jsonl; finished matrices are skipped
  python classes.py count         totals of classes_done.jsonl
A row is one of the twelve classes, with the pattern x that has x_i=x_j=1.  Its type is 16+(mask of the special sites with x_l=-1).
A column is one of the other sites, written as the set T of the rows with x_l=-1.   Units of 1/170: v_x <= 8.
Compile classes.c first (the command is in its first line).  The class Checker reads only the log and tests everything with integers."""
SPECIAL=[16+t for t in (0,0,0,0,7,7,11,11,13,13,14,14)]      # treated in structure.py and the following programs
import numpy as np,ctypes as ct,itertools,os,sys,time,json
from collections import Counter,defaultdict
from multiprocessing import Pool
D=None; CUTM=8000; EB=np.zeros((CUTM+2,3),np.int32); CB=np.zeros((13*(CUTM+2),22),np.int32)
class Checker:
    def __init__(s,ty,start=None):
        """start: None for the whole search, or (columns, numbers r still needed, possible columns) for one part"""
        s.ty=[int(t) for t in ty]; s.g=np.array([t>>4 for t in s.ty]); m=[bin(t&15).count('1') for t in s.ty]
        assert sum(s.g)==12 and all(sum(t>>r&1 for t in s.ty)==6 for r in range(4))
        s.b6=np.array([[1-g,1-g]+[(t>>r&1)^(1-g) for r in range(4)] for t,g in zip(s.ty,s.g)]).T      # 6 x 12 actual bits
        s.dif=np.array([[0,0]+[t>>r&1 for r in range(4)] for t in s.ty]).T
        al={T for T in range(4096) if bin(T).count('1')==7}; s.st=[([],[9-a for a in m],al,[False])]; s.n=s.nx=s.nh=0; s.done=False; s.err=[]; s.cls={}; s.r0=s.st[0][1]; s.whole=start is None; s.later=[]; s.sol=[]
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
            elif c==6: assert len(pre)==12; s.sol.append(list(pre)); fl[0]=True
            else: s.err.append(('event',c))
        s.cert(ne,nk,P,L); return 0
    def cert(s,ne,nk,P,L):
        cn=EB[:ne,2]; code=EB[:ne,0]; need=np.isin(code,(1,4,5))
        if (need&(cn==0)).any(): s.err.append('no certificate')
        if cn.sum()!=nk: s.err.append('count')
        ev=np.repeat(np.arange(ne),cn); C=CB[:nk].astype(np.int64); kind=C[:,0]; lam_lo=C[:,2]; lam_hi=C[:,3]; neg=lam_hi<0
        dif=(P[:,:,None]>>np.arange(12)&1); act=dif^(1-s.g)       # ne x 12 columns x 12 rows
        A=np.zeros((nk,12),np.int64); B=np.zeros(nk,np.int64); o=np.zeros(nk,bool)
        w=np.nonzero(kind==1)[0]; A[w]=1; B[w]=80; o[w]=True
        w=np.nonzero(kind==2)[0]; o[w]=(C[w,4]>=0)&(C[w,4]<4); A[w]=s.dif[2+(C[w,4]&3)]; B[w]=45
        w=np.nonzero(kind==3)[0]; pos=C[w,10:]; j=pos.argmax(1); o[w]=(pos.sum(1)==1)&(pos.max(1)==1)&(pos.min(1)==0)&(j<L[ev[w]]); A[w]=dif[ev[w],j]; B[w]=45
        w=np.nonzero(kind==4)[0]; c6=C[w,4:10]; c12=C[w,10:]; k=C[w,1]; o[w]=~neg[w]&(c6[:,1]==0)&((c12!=0)<=(np.arange(12)<L[ev[w],None])).all(1)
        F=c6@s.b6+np.einsum('ij,ijk->ik',c12,act[ev[w]])-k[:,None]; A[w]=F*(F-1); S=c6.sum(1)+c12.sum(1); q=(c6**2).sum(1)+(c12**2).sum(1); B[w]=45*(S*S+q)-90*(2*k+1)*S+170*k*(k+1)
        w=np.nonzero((kind==5)|(kind==6))[0]
        if len(w):        # condition (e).  R columns are still to come; r[x] of them contain the row x; lo<=u<=hi with x.y=4u-2
            es,iw=np.unique(ev[w],return_inverse=True); R=12-L[es]; on=np.arange(12)<L[es,None]; r=np.array(s.r0)-(dif[es]*on[:,:,None]).sum(1)
            z=(2*act[es]-1)*on[:,:,None]; b=2*s.b6-1; e=(6+L[es,None,None]+b.T@b+np.einsum('ejx,ejy->exy',z,z))//2      # agreements of the rows x,y so far
            a,b=r[:,:,None],r[:,None,:]; tot=a+b; rr=R[:,None,None]; c0=np.maximum(0,tot-rr); c1=np.minimum(a,b); same=s.g[:,None]==s.g
            lo=np.where(same,e+rr-tot+2*c0,e+tot-2*c1); hi=np.where(same,e+rr-tot+2*c1,e+tot-2*c0); fine=((r>=0)&(r<=R[:,None])).all(1)
            assert (lo%2==0).all() and (hi%2==0).all(); lo=(lo-8)//2; hi=(hi-8)//2; W=np.where(lo>1,lo*(lo-1)//2,np.where(hi<0,hi*(hi-1)//2,0))
            W[:,np.arange(12),np.arange(12)]=10        # x.x=18, so u=5
            q=kind[w]==5; v=w[q]; j=iw[q]; x=C[v,4]; y=C[v,5]; u=C[v,1]; ok=(x>=0)&(x<12)&(y>=0)&(y<12)&(x!=y); x=x*ok; y=y*ok; o[v]=ok&fine[j]&~neg[v]&(u>=5)&(((lo[j,x,y]>=1)&(u<=4+lo[j,x,y]))|((hi[j,x,y]<=0)&(u<=5-hi[j,x,y]))); A[v,x]=u; A[v,y]=u; B[v]=90        # (4+u)(v_x+v_y)<=90 for u>=1, (5-u)(v_x+v_y)<=90 for u<=0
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
    if D is None: D=ct.CDLL(os.path.abspath('classes.dll')); D.tune(0,2); D.eig(1); D.run.argtypes=[ct.c_void_p,ct.c_longlong,ct.c_int,ct.c_longlong,ct.c_void_p,ct.c_void_p]; D.setlog.argtypes=[ct.c_void_p]*3; D.part.argtypes=[ct.c_void_p,ct.c_int,ct.c_void_p,ct.c_int,ct.c_void_p,ct.c_longlong,ct.c_int,ct.c_longlong,ct.c_void_p,ct.c_void_p]
    K=Checker(t,start)
    def fl(a,b):
        try: return K.flush(a,b)
        except Exception as e: K.err.append(repr(e)); return 0
    cb=FT(fl); D.setlog(EB.ctypes.data,CB.ctypes.data,ct.cast(cb,ct.c_void_p)); t=np.asarray(t,np.int32); I=np.zeros(32,np.int64); O=np.zeros((64,12),np.int32)
    if start: p=np.array(start[0],np.int32); al=np.array(start[2],np.int32); D.tune(0,len(p)+1); r=D.part(t.ctypes.data,len(p),p.ctypes.data,len(al),al.ctypes.data,10**10,20,3000,I.ctypes.data,O.ctypes.data)
    else: D.tune(0,2); D.later(k); r=D.run(t.ctypes.data,10**10,20,3000,I.ctypes.data,O.ctypes.data)
    return i,r,K.done and len(K.st)==1 and not K.err,K.nx,K.n,I[10:23].tolist(),K.err,K.nh,K.later,K.sol
# ---- the matrices
PM=[[sum((t>>p[r]&1)<<r for r in range(4)) for t in range(16)] for p in itertools.permutations(range(4))]
def matrices():
    """count vectors (number of rows of each of the 16 types) with 12 rows and column sums 6; one from each class under the 24 permutations of the columns"""
    def half(ts):
        H=defaultdict(list)
        def go(i,cur,n,c):
            if i==len(ts): H[n,c].append(tuple(cur)); return
            for k in range(13-n):
                d=tuple(c[r]+k*(ts[i]>>r&1) for r in range(4))
                if max(d)>6: break
                go(i+1,cur+[k],n+k,d)
        go(0,[],0,(0,)*4); return H
    A=half(range(8)); B=half(range(8,16)); M={a+b for (n,c),L in A.items() for a in L for b in B.get((12-n,tuple(6-x for x in c)),[])}
    fix=0; out=[]
    for m in M:
        im=[]
        for p in PM:
            q=[0]*16
            for t in range(16): q[p[t]]+=m[t]
            im.append(tuple(q))
        fix+=im.count(m)
        if m==max(im): out.append([16+t for t in range(16) for _ in range(m[t])])
    assert fix==24*len(out); return len(M),sorted(out)
def quick(t):
    global D
    if D is None: job((0,[16]*6+[31]*6)); D.root.argtypes=[ct.c_void_p]
    if D.root(np.asarray(t,np.int32).ctypes.data): return 0
    r=job((0,t)); assert r[1]==-2 and r[2] and r[3]==1,(t,r); return 1
SOLS=[]
def makelist(np_):
    n,al=matrices(); print('matrices up to permutations of the rows',n,' and of the columns',len(al),'(also by the lemma of Burnside)')
    with Pool(np_) as p: q=np.array(p.map(quick,al,chunksize=10))
    np.save('classes_roots.npy',np.array(al,np.int32)[q==0]); print('excluded by the six sites, every exclusion checked:',int(q.sum()),' left',int((q==0).sum()))
def search(np_,limit):
    A=np.load('classes_roots.npy'); f='classes_done.jsonl'; done={json.loads(l)[0] for l in open(f)} if os.path.exists(f) else set(); todo=[i for i in range(len(A)) if i not in done and sorted(A[i].tolist())!=sorted(SPECIAL)]; t0=time.time()
    with Pool(np_) as p, open(f,'a') as g:
        for a in p.imap_unordered(job,[(i,A[i].tolist()) for i in todo]):
            g.write(json.dumps(a)+'\n'); g.flush(); print(a[0],'result',a[1],'accepted',a[2],a[6][:3],'nodes',a[4],'%.0f s'%(time.time()-t0),flush=True)
if __name__=='__main__':
    a=sys.argv[1:]
    if a[0]=='list': makelist(int(a[1]))
    elif a[0]=='search': search(int(a[1]),0)
    else:
        r=[json.loads(l) for l in open('classes_done.jsonl')]; A=np.load('classes_roots.npy'); print('matrices',len(A),'finished',len({x[0] for x in r}),'without a solution',sum(x[1]==0 for x in r),'accepted',sum(x[2] for x in r),'errors',sum(len(x[6]) for x in r),'left for later',sum(len(x[8]) for x in r),'nodes',sum(x[4] for x in r),'exclusions',sum(x[3] for x in r)); print('open:',[A[i].tolist() for i in range(len(A)) if i not in {x[0] for x in r}])
