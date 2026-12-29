"""Heavy sets for the matrices left on 18 sites with 28 classes.

A law with 28 classes gives numbers p_x = 8 q_x, 0 <= p_x < 8, with sum p_x x x^T = 2M, M = 4C - 90 I + 5J.
A class is heavy if p >= 3 and small if p <= 1/2.  The small classes span the eigenspace of C for 24.
Every conclusion "this heavy set is impossible" is confirmed in exact integer arithmetic:
floating point is used only to propose vectors v and multipliers.
"""
import os,sys
os.environ["OPENBLAS_NUM_THREADS"]="1"
import json,itertools,collections,time,pickle
import numpy as np
from scipy.optimize import linprog
import scipy.sparse as sp
from sixtriples import matrix,X,tri
X=X.astype(np.int64); TI=np.array(tri); J18=np.ones((18,18),int)
PAT=[(a,b) for a in(1,-1) for b in(1,-1)]
def pats(Y):
    "for each class in Y the 3264 triple patterns that contain it (rows: patterns)"
    p=X[Y][:,TI[:,0]]*X[Y][:,TI[:,1]]; q=X[Y][:,TI[:,0]]*X[Y][:,TI[:,2]]
    return np.stack([(p==a)&(q==b) for a,b in PAT],2).reshape(len(Y),4*len(TI)).T
def prod_(Y,Z): return ((X[Y]@X[Z].T)**2-4)//32
class Data:
    def __init__(s,row):
        _,_,C=matrix(row); C=C.astype(np.int64); M=4*C-90*np.eye(18,dtype=np.int64)+5; s.C,s.M=C,M
        i,j,k=TI.T
        s.B2=np.stack([27+a*M[i,j]+b*M[i,k]+a*b*M[j,k] for a,b in PAT],1).ravel()     # twice the sum of p over a pattern
        s.K=np.stack([28+a*C[i,j]+b*C[i,k]+a*b*C[j,k] for a,b in PAT],1).ravel()//4    # number of classes in a pattern
        m2=np.full(len(X),16)
        for u in np.array_split(np.arange(len(X)),20): m2[u]=np.minimum(16,np.where(pats(u),s.B2[:,None],99).min(0))
        s.H=np.where(m2>6)[0]; s.big=m2[s.H]>10                                       # p<=5 for the heavy classes that are not big
        assert not ((s.B2<=6)&(s.K<2)).any()                                          # so p=3 cannot be the bound itself
        t=np.einsum('ij,jk,ik->i',X,C,X)-432; assert (t%32==0).all(); s.t=t//32; assert s.t.min()>=1
        s.delta=int(18-np.linalg.matrix_rank((C-24*np.eye(18)).astype(float),tol=1e-6)); s.F1=C; s.F2=2*M; s.F3=3*C-2*M
def neg(F):
    "an integer vector v with v^T F v < 0, checked exactly, or None"
    w,V=np.linalg.eigh(F.astype(float))
    if w[0]>-1e-7: return None
    v=np.rint(V[:,0]*10000).astype(np.int64); return v if int(v@F@v)<0 else None
def sets(d,only=None):
    "all heavy sets that pass the counting conditions; only: restrict to this set of big classes"
    big,H,t=d.big,d.H,d.t; hb=H[big]; G=H[~big]; mg=pats(G).astype(int); mb=pats(hb).astype(int); W=prod_(G,G); np.fill_diagonal(W,0); Wb=prod_(G,hb); Wa=prod_(np.arange(len(X)),hb); WB=prod_(hb,hb); np.fill_diagonal(WB,0)
    lim=np.minimum(d.B2//6,d.K); nd=np.where(d.B2-6*d.K>0)[0]; need=(d.B2-6*d.K)[nd]; mgn=mg[nd]
    out=[]; st=collections.Counter(); oo=[np.outer(X[g],X[g]) for g in G]; num=0
    for r in range(len(hb)+1) if only is None else [len(only)]:
        for Bs in itertools.combinations(range(len(hb)),r) if only is None else [only]:
            Bs=list(Bs); c0=mb[:,Bs].sum(1); wbb=WB[np.ix_(Bs,Bs)].sum(1)
            if (c0>lim).any() or (t[hb[Bs]]-wbb<0).any(): continue
            tg=t[G]-Wb[:,Bs].sum(1); PB=X[hb[Bs]].T@X[hb[Bs]]
            if neg(d.F2-3*PB) is not None or neg(d.F1-PB) is not None: continue
            oth=np.ones(len(X),bool); oth[hb[Bs]]=False; z0=bool(((t-Wa[:,Bs].sum(1)==0)&oth).any()); n10=10*c0[nd]
            def rec(Z,c,S,cand):
                ts=tg[Z]-W[np.ix_(Z,Z)].sum(1)
                if Z and (neg(d.F2-3*PB-3*S) is not None or neg(d.F1-PB-S) is not None): return
                st['heavy sets']+=1
                if (z0 or ts.sum()>=d.delta) and (n10+4*mgn[:,Z].sum(1)>=need).all():
                    st['counting conditions']+=1
                    if neg(d.F3+5*PB+2*S) is None: out.append((tuple(int(x) for x in hb[Bs]),tuple(int(x) for x in G[Z]),z0))
                tb=t[hb[Bs]]-wbb-Wb[np.ix_(Z,Bs)].sum(0)
                for q,x in enumerate(cand):
                    e=c+mg[:,x]; Y=Z+[x]
                    if (n10+4*mgn[:,Z+cand[q:]].sum(1)<need).any(): return       # some triple can no longer reach its sum
                    if (e>lim).any() or (tg[Y]-W[np.ix_(Y,Y)].sum(1)<0).any() or (tb-Wb[x,Bs]<0).any(): continue
                    f=np.array(cand[q+1:],int)
                    if len(f):
                        full=e>=lim; f=f[~mg[:,f][full].any(0)]
                        f=f[(tg[f]-W[np.ix_(f,Y)].sum(1)>=0)]
                    rec(Y,e,S+oo[x],[int(v) for v in f])
            rec([],c0.copy(),np.zeros((18,18),np.int64),[int(x) for x in np.where(tg>=0)[0]])
    st['eigenvalue tests']=len(out); return out,st
def farkas(A,b,ub,y):
    "exact: y>=0 integer, A x<=b, 0<=x<=ub impossible because min over the box of y^T A x exceeds y^T b"
    y=[int(v) for v in np.rint(np.maximum(y,0)*1e18)]; n=[i for i,v in enumerate(y) if v]; r=np.zeros(A.shape[1],dtype=object)     # eigenvalue rows have large entries and tiny multipliers
    for i in n: r=r+int(y[i])*A[i].astype(object)
    return sum(int(v)*int(u) for v,u in zip(r,ub) if v<0)>sum(int(y[i])*int(b[i]) for i in n)
def solve(d,z,goal=None,extra=None,maxit=60,T=20):
    """Unknown: e_x=p_x-3 for the heavy classes and the numbers l_x of their small neighbours.  All rows are integers.
    goal=None: look for a contradiction.  goal=vector g: floating minimum of g.e.  extra=(row for e, right side): one more inequality."""
    B,Z,z0=z; HH=np.array(B+Z,int); nb=len(B); h=len(HH); XH=X[HH]; W=prod_(HH,HH); np.fill_diagonal(W,0); mh=pats(HH).astype(np.int64); c=mh.sum(1); b0=XH.T@XH; T0=time.time()
    own=np.arange(h); r=d.t[HH]-W.sum(1); ub=np.r_[np.full(nb,5),np.full(h-nb,2),np.where(own<nb,r if z0 else 0,r)]
    up=np.where(own<nb,80 if z0 else 77,75); corr=np.where(own<nb,0,2); A=[];b=[]
    for x in range(h):
        base=5*int(W[x].sum())-30; co=-10*W[x]; co[x]-=100; l=np.zeros(h,np.int64); l[x]=1                 # Proposition (3), times 10
        A+=[np.r_[co,25*l],np.r_[-co,-corr[x]*l]]; b+=[-10*base-50*int(r[x]),10*base+int(up[x]*r[x])]
    O=np.zeros((len(mh),h),int); R=np.unique(np.vstack([np.hstack([10*mh,O,(5*d.B2-30*c)[:,None]]),np.hstack([-10*mh,O,(30*d.K-5*d.B2)[:,None]])]),axis=0)
    A+=list(R[:,:-1])+[np.r_[-10*np.ones(h,int),25*np.ones(h,int)],np.r_[np.zeros(h,int),-np.ones(h,int)]]; b+=list(R[:,-1])+[300,-d.delta]
    if extra: A.append(np.r_[extra[0],np.zeros(h,int)]); b.append(extra[1])
    A=np.array(A); b=np.array(b); L=[(d.F2-3*b0,-1),(d.F3,1)]
    for it in range(maxit):
        q=lp(A,b,ub,None if goal is None else np.r_[goal,np.zeros(h)])
        if q is None: return None if goal is not None else ('solver',it)
        if goal is None and q[1]>1e-9:
            if farkas(A,b,ub,q[2]): return 'impossible',it
            if q[1]>1e-4: return 'not confirmed',it,q[1]
        e=q[0][:h]; new=[];rh=[]
        for F,ce in L:
            w,V=np.linalg.eigh(F+(XH.T*(ce*e))@XH)
            for m in range(4):
                if w[m]<-1e-6: v=np.rint(V[:,m]*1000).astype(np.int64); new.append(np.r_[-ce*(XH@v)**2,np.zeros(h,np.int64)]); rh.append(int(v@F@v))
        if not new or time.time()-T0>T: break
        A=np.vstack([A,np.array(new)]); b=np.r_[b,rh]
    return q[1] if goal is not None else ('left',it)
def lp(A,b,ub,goal=None):
    "goal=None: smallest t>=0 with A x<=b+t (rows scaled), 0<=x<=ub, and the multipliers.  Otherwise: minimum of goal.x"
    sc=np.maximum(np.abs(A).max(1),1).astype(float); n=A.shape[1]
    if goal is None: q=linprog(np.r_[np.zeros(n),1.],A_ub=sp.csr_matrix(np.hstack([A/sc[:,None],-np.ones((len(A),1))])),b_ub=b/sc,bounds=[(0,x) for x in ub]+[(0,None)],method='highs')
    else: q=linprog(goal,A_ub=sp.csr_matrix(A/sc[:,None]),b_ub=b/sc,bounds=[(0,x) for x in ub],method='highs')
    if q.status!=0: return None
    y=-q.ineqlin.marginals/sc; return q.x[:n],q.fun,y/max(y.max(),1e-300)
U=1000                                                       # unit for the bounds of e
def ranges(d,z):
    "integers lo,hi with lo<=1000 e<=hi, both confirmed exactly"
    B,Z,_=z; h=len(B+Z); top=[5*U]*len(B)+[2*U]*len(Z); lo=[0]*h; hi=list(top)
    for x in range(h):
        g=np.zeros(h,int); g[x]=1
        for sg in (1,-1):
            f=solve(d,z,goal=sg*g)
            if f is None: continue
            v=int(np.floor((f-.01)*U)) if sg>0 else int(np.ceil((.01-f)*U))
            if sg>0 and v>0 and solve(d,z,extra=(U*g,v))[0]=='impossible': lo[x]=v
            if sg<0 and v<top[x] and solve(d,z,extra=(-U*g,-v))[0]=='impossible': hi[x]=v
    return np.array(lo),np.array(hi)
IU=np.triu_indices(18,1)
def orbit_test(d,z,limit=12000):
    """One variable for every orbit of classes that can still be used, under the permutations that fix C and every heavy class.
    z: used (average over the orbit), s: small, p: the number p."""
    B,Z,z0=z; HH=np.array(B+Z,int); nb=len(B); h=len(HH); lo,hi=ranges(d,z); WA=prod_(np.arange(len(X)),HH); r=d.t-WA.sum(1); mh=pats(HH).astype(np.int64); c=mh.sum(1); W=prod_(HH,HH); np.fill_diagonal(W,0)
    ok=r>=0; ok[HH]=False; room=U*(d.B2-6*c)-2*mh@lo; V=np.full(len(X),6*U)          # 2U p_y<=V
    for u in np.array_split(np.arange(len(X)),20):
        m=pats(u); ok[u]&=~(m&(c>=d.K)[:,None]).any(0); V[u]=np.minimum(6*U,np.where(m,room[:,None],10**9).min(0))
    L=5*U*r+WA@(5*U-hi); ok&=(L<=5*V)&(L<30*U)                                            # 10U p_y>=L
    w=WA[:,nb:].sum(1); sm=(((w==1)&(r==0))|((w==0)&(r==0)))&(L<=5*U)
    N=np.array(d.C,dtype=object)
    for n,x in enumerate(HH): N=N+100*2**n*np.outer(X[x],X[x])
    gens=[np.array(p) for p in automorphisms(N)]; seen=~ok; O=[]
    for y in np.where(ok)[0]:
        if seen[y]: continue
        seen[y]=True; todo=[y]; mem=[y]
        while todo:
            v=X[todo.pop()]
            for p in gens:
                q=v[p]; q=IDX[(q if q.tobytes() in IDX else -q).tobytes()]
                if not seen[q]: seen[q]=True; todo.append(q); mem.append(q)
        O.append(mem)
    n=len(O)
    if n==0: return 'impossible',0
    if n>limit: return 'too many orbits',n
    y=np.array([o[0] for o in O]); z_=np.array([len(o) for o in O]); F=np.stack([(X[o][:,IU[0]]*X[o][:,IU[1]]).sum(0) for o in O],1); FH=(X[HH][:,IU[0]]*X[HH][:,IU[1]]).T; WY=WA[y].T*z_
    # columns: e, and for every orbit the choices (not small, p=L), (not small, p=V), (small, p=L), (small, p=1/2).  Numbers p are in units of 1/(10U)
    a=[np.arange(n),np.arange(n)]; pv=[L[y],5*V[y]]; q=np.where(sm[y])[0]; a+=[q,q]; pv+=[L[y][q],np.full(len(q),5*U)]; small=np.r_[np.zeros(2*n,int),np.ones(2*len(q),int)]; a=np.concatenate(a); pv=np.concatenate(pv); m=len(a); k=len(IU[0]); O0=lambda *a:np.zeros(a,np.int64); ee=np.eye(h,dtype=np.int64)
    E=np.vstack([np.hstack([O0(k,h),F[:,a]]),np.hstack([10*U*FH,F[:,a]*pv]),np.r_[O0(h),z_[a]][None],np.r_[np.full(h,10*U),z_[a]*pv][None],np.hstack([10*U*(10*ee+W),WY[:,a]*(pv-80*U)]),np.hstack([O0(h,h),WY[:,a]])])
    g=np.r_[d.C[IU]-FH.sum(1),10*U*(2*d.M[IU]-3*FH.sum(1)),28-h,10*U*(54-3*h),10*U*(5*W.sum(1)-30),d.t[HH]-W.sum(1)]; Q=np.unique(np.c_[E,g],axis=0); E,g=Q[:,:-1],Q[:,-1]
    A=np.vstack([E,-E,np.r_[O0(h),-z_[a]*small][None],np.hstack([U*ee,O0(h,m)]),np.hstack([-U*ee,O0(h,m)])]); b=np.r_[g,-g,-d.delta,hi,-lo]; ub=np.r_[np.full(nb,5),np.full(h-nb,2),np.ones(m,int)]
    q=lp(A,b,ub)
    if q is None: return 'solver',n
    if q[1]>1e-9: return ('impossible' if farkas(A,b,ub,q[2]) else 'not confirmed'),n,q[1]
    return 'left',n,np.round(q[0][:h],3).tolist()
def automorphisms(C):
    "permutations g of the sites with C[g,g]=C: a set of generators of the whole group, found by backtracking"
    C=np.array(C).tolist(); sig=[sorted(r) for r in C]; gens=[]
    def ext(g,used):
        k=len(g)
        if k==18: return list(g)
        for y in range(18):
            if not used>>y&1 and sig[y]==sig[k] and all(C[k][a]==C[y][g[a]] for a in range(k)):
                g.append(y); r=ext(g,used|1<<y)
                if r: return r
                g.pop()
    for i in range(18):
        for j in range(i+1,18):
            if sig[i]==sig[j] and all(C[i][a]==C[j][a] for a in range(i)):
                g=ext(list(range(i))+[j],(1<<i)-1|1<<j)
                if g: gens.append(g)
    return gens
IDX={x.tobytes():i for i,x in enumerate(X)}
def orbits(d,o):
    "one representative of every orbit of heavy sets"
    gens=automorphisms(d.C); C=d.C; H=[int(x) for x in d.H]; pos={(z[0],z[1]):n for n,z in enumerate(o)}; par=list(range(len(o)))
    def find(a):
        while par[a]!=a: par[a]=par[par[a]]; a=par[a]
        return a
    for g in gens:
        g=np.array(g); assert (C[np.ix_(g,g)]==C).all(); mp={}
        for x in H:
            y=X[x][g]; mp[x]=IDX[(y if y.tobytes() in IDX else -y).tobytes()]
        for n,z in enumerate(o):
            m=pos.get((tuple(sorted(mp[x] for x in z[0])),tuple(sorted(mp[x] for x in z[1]))))
            if m is None: continue
            a,b=find(n),find(m)
            if a!=b: par[max(a,b)]=min(a,b)
    size=collections.Counter(find(n) for n in range(len(o))); return [(o[n],size[n]) for n in sorted(size)],len(gens)
def bigsets(d):
    "one set of big classes from every orbit"
    hb=[int(x) for x in d.H[d.big]]; at={x:n for n,x in enumerate(hb)}; perms=[]
    for g in automorphisms(d.C):
        g=np.array(g); p=[]
        for x in hb: y=X[x][g]; p.append(at[IDX[(y if y.tobytes() in IDX else -y).tobytes()]])
        perms.append(p)
    seen=set(); out=[]
    for r in range(len(hb)+1):
        for Bs in itertools.combinations(range(len(hb)),r):
            if Bs in seen: continue
            todo=[Bs]; seen.add(Bs); n=0
            while todo:
                B=todo.pop(); n+=1
                for p in perms:
                    q=tuple(sorted(p[b] for b in B))
                    if q not in seen: seen.add(q); todo.append(q)
            out.append((Bs,n))
    return out
def enum(a):
    i,row,only=a; T0=time.time(); d=Data(row); o,st=sets(d,only); r,g=orbits(d,o) if o else ([],0); return i,only,st,r,time.time()-T0
def test(a):
    i,row,part=a; d=Data(row); out=[]; T0=time.time()
    for z,m in part:
        r=solve(d,z)
        if r[0]!='impossible': r=orbit_test(d,z)+('orbits',)
        out.append((z,m,r))
    return i,out,time.time()-T0
def main(F,L,workers,name,share=25):
    "all matrices in one queue; a line is printed when a matrix is finished"
    import queue
    from multiprocessing import Pool
    rows=json.load(open(F+'/structures_18.json')); Q=queue.Queue(); todo=list(L); S={}; R={}; busy=0; T0=time.time()
    err=lambda e:Q.put(('error',repr(e)))
    with Pool(workers) as p:
        def start(i):
            d=Data(rows[i]); bs=sorted(bigsets(d),key=lambda v:len(v[0])); S[i]=dict(h=(len(d.H),int(d.big.sum()),d.delta),big=len(bs),open=len(bs),st=collections.Counter(),K=collections.Counter(),reps=0,left=[],cpu=0.)
            for b,_ in bs: p.apply_async(enum,((i,rows[i],b),),callback=lambda v:Q.put(('enum',v)),error_callback=err)
            return len(bs)
        while todo or busy:
            while todo and busy<3*workers: busy+=start(todo.pop(0))
            k,v=Q.get(); busy-=1
            if k=='error': raise RuntimeError(v)
            i=v[0]; s=S[i]; s['open']-=1; s['cpu']+=v[-1]
            if k=='enum':
                s['st']+=v[2]; o=v[3]; s['reps']+=len(o)
                for a in range(0,len(o),share): p.apply_async(test,((i,rows[i],o[a:a+share]),),callback=lambda v:Q.put(('test',v)),error_callback=err); busy+=1; s['open']+=1
            else:
                for z,m,q in v[1]:
                    s['K'][q[0]+(' (%s)'%q[-1] if type(q[-1])==str and q[-1]!='impossible' else '')]+=1
                    if q[0]!='impossible': s['left'].append((z,m,q))
            if not s['open']:
                l=s['left']; R[i]=(s['h'],s['big'],dict(s['st']),s['reps'],dict(s['K']),l); print(i,rows[i][0],*R[i][:5],'EXCLUDED' if not l else 'OPEN %d'%len(l),'cpu',round(s['cpu']),'time',round(time.time()-T0),flush=True); pickle.dump(R,open(name,'wb')); del S[i]
if __name__=="__main__": main(sys.argv[1],json.load(open('open.json')) if sys.argv[2]=='all' else [int(i) for i in sys.argv[2].split(',')],int(sys.argv[3]),sys.argv[4])
