"""Planted examples for heavysets7.py.  28 classes with few large W are taken by a random local search, and p is the solution of
10 p_y = sum W_yx (8-p_x).  Then all relations used by the program hold, with other totals.  The true numbers must satisfy every row."""
import heavysets7 as h, numpy as np, sys, time, collections
from heavysets7 import X,TI,PAT,pats,prod_,Data
src=open(h.__file__,encoding='utf-8').read(); src=src.replace('maxit=60','maxit=5'); src=src.replace('b+=list(R[:,-1])+[300,-d.delta]','b+=list(R[:,-1])+[10*(84-d.P),-d.delta]').replace('10*U*(54-3*h)','10*U*(d.P-3*h)'); assert src.count('d.P')==2
exec(compile(src.split('if __name__')[0],'h','exec')); rng=np.random.default_rng(int(sys.argv[1])); T0=time.time(); n=0; stat=collections.Counter(); worst=0.
def image(u,g):
    v=X[u][g]; return h.IDX[(v if v.tobytes() in h.IDX else -v).tobytes()]
def plant():
    "28 classes, invariant under a permutation g of the sites of order 2; g also gives the symmetry of the numbers p"
    g=np.arange(18); q=rng.permutation(18); m=int(rng.integers(1,7))
    for a in range(m): g[q[2*a]],g[q[2*a+1]]=q[2*a+1],q[2*a]
    im=np.array([image(u,g) for u in range(len(X))]); fixed=np.where(im==np.arange(len(X)))[0]
    def draw():
        if rng.random()<.5 and len(fixed)>30: return (int(rng.choice(fixed)),)
        u=int(rng.integers(len(X))); return tuple(sorted({u,int(im[u])}))
    U=[]; 
    while len(U)<28:
        o=draw()
        if len(U)+len(o)<=28 and not set(o)&set(U): U+=list(o)
    for _ in range(int(rng.integers(60,300))):
        W=prod_(U,U); np.fill_diagonal(W,0); k=U[int(np.argmax(W.sum(1)+rng.random(28)*2))]; o={k,int(im[k])}; V=[u for u in U if u not in o]; best=None
        for _ in range(60):
            n=[]
            while len(n)<len(o):
                c=draw()
                if len(n)+len(c)<=len(o) and not set(c)&set(V+n): n+=list(c)
            w=prod_(n,V).sum()
            if best is None or w<best[0]: best=(w,n)
        U=V+best[1]
        if W.sum()<rng.integers(90,130): break
    W=prod_(U,U); np.fill_diagonal(W,0); p=np.linalg.solve(10*np.eye(28)+W,8.*W.sum(1)); return np.array(U),W,p
real=lp
def check(A,b,ub,goal=None):
    global worst
    f=sys._getframe(1).f_locals; e=np.array([P_[x]-3 for x in Zs])
    if 'pv' in f:
        O,a,pv,small,L,V,y=(f[k] for k in('O','a','pv','small','L','V','y')); n0=len(O); w=np.zeros(len(a)); where={u:i for i,o in enumerate(O) for u in o}; q=np.where(f['sm'][y])[0]; at={int(v):2*n0+i for i,v in enumerate(q)}
        for u,p in P_.items():
            if u in Zs: continue
            i=where[u]; s=len(O[i]); lo=L[y[i]]/(10*U); hi=V[y[i]]/(2*U); assert lo-1e-9<=p<=hi+1e-9,(lo,p,hi)
            if p<=.5: j,k,hi=at[i],at[i]+len(q),.5; stat['small']+=1
            else: j,k=i,n0+i
            t=0 if hi-lo<1e-12 else (p-lo)/(hi-lo); w[j]+=(1-t)/s; w[k]+=t/s
        x=np.r_[e,w]; stat['orbit tests']+=1; stat['orbits smaller than classes']+=n0<sum(map(len,O))
    else: x=np.r_[e,own_]; stat['rows for l']+=1
    sc=np.maximum(np.abs(A).max(1),1); v=(A@x-b)/sc
    if f.get('extra'): v=v[~((A==np.r_[f['extra'][0],np.zeros(len(e))]).all(1)&(b==f['extra'][1]))]       # the additional assumption is false on purpose
    if 'pv' in f:
        # in the search M is a function of C, so permutations that preserve C also preserve M; in an example this has to be tested
        inv=all(abs(d.M[np.ix_(g,g)]-d.M).max()<1e-9 for g in f['gens']); stat['orbit tests with M preserved' if inv else 'orbit tests with M not preserved']+=1; print('   seed',sys.argv[1],'orbit test, violation',v.max(),'M preserved',inv,'group generators',len(f['gens']),flush=True)
        if not inv: return np.zeros(len(ub)),0.,None
    v=v.max(); worst=max(worst,float(v)); assert v<1e-5,(v,'pv' in f)
    assert (x<=ub+1e-6).all() and (x>-1e-9).all()
    return (np.zeros(len(ub)),0.,None) if 'pv' in f else real(A,b,ub,goal)       # for the orbit test only the rows are tested
lp=check
def farkas_(A,b,ub,y): stat['CONTRADICTION']+=1; return farkas0(A,b,ub,y)
farkas0=farkas
ranges0=ranges; rng2=np.random.default_rng(1)
while time.time()-T0<float(sys.argv[2]):
    Us,W,p=plant()
    if p.min()<=0 or p.max()>=8 or not (p<=.5).any(): stat['not usable']+=1; continue
    P_={int(u):float(v) for u,v in zip(Us,p)}
    class D: pass
    d=D(); XX=X[Us]; d.C=XX.T@XX; d.P=float(p.sum()); d.M=(XX.T*p)@XX/2; i,j,k=TI.T; M=d.M
    d.K=np.stack([28+a*d.C[i,j]+b*d.C[i,k]+a*b*d.C[j,k] for a,b in PAT],1).ravel()//4; d.B2=np.stack([d.P/2+a*M[i,j]+b*M[i,k]+a*b*M[j,k] for a,b in PAT],1).ravel()
    m2=np.full(len(X),16.)
    for u in np.array_split(np.arange(len(X)),20): m2[u]=np.minimum(16,np.where(pats(u),d.B2[:,None],99).min(0))
    d.F1=d.C; d.F2=2*d.M; d.F3=3*d.C-2*d.M; d.t=(np.einsum('ij,jk,ik->i',X,d.C,X)-432)//32; d.delta=int((p<=.5).sum())
    hv=[u for u in P_ if P_[u]>=3]; assert all(m2[u]>=2*P_[u]-1e-6 for u in P_)
    B=tuple(sorted(u for u in hv if m2[u]>10)); Z=tuple(sorted(u for u in hv if m2[u]<=10)); Zs=list(B+Z)
    if any(d.t[u]<1 for u in P_): stat['a class without neighbour']+=1; continue
    own_=np.zeros(len(Zs),int)
    for u,p_ in P_.items():
        if p_>.5: continue
        nb_=[(x in B,n) for n,x in enumerate(Zs) if prod_([u],[x])[0,0]]; assert nb_; own_[min(nb_)[1]]+=1
    if len(Zs)>16 or not Zs: stat['too many heavy']+=1; continue
    ok=np.ones(len(X),bool); ok[list(B)]=False; z=(B,Z,bool(((d.t-prod_(np.arange(len(X)),list(B)).sum(1)==0)&ok).any()) if B else False); r0=solve(d,z)
    e=np.array([P_[x]-3 for x in Zs])
    if n%8==0: lo,hi=ranges0(d,z); stat['bounds by the program']+=1
    else: top=np.r_[np.full(len(B),5*U),np.full(len(Z),2*U)]; lo=np.floor(e*U*rng2.random(len(e))).astype(int); hi=np.ceil(e*U+(top-e*U)*rng2.random(len(e))).astype(int)
    ranges=lambda d,z:(lo,hi)
    assert (lo/U<=e+1e-9).all() and (hi/U>=e-1e-9).all()
    r=orbit_test(d,z,limit=30000); stat[r0[0]]+=1; stat['orbit: '+r[0]]+=1; n+=1
print(n,'examples; largest relative violation',worst,dict(stat))
