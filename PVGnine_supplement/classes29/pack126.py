"""python pack126.py certificates126.npz 4
Writes logs126.npz from the files of exact5.py, five_orb.py, cert10.py and finish.py:
 (1) the 9698 pairs of a fifth split, and for each of them a permutation of the sites to one of the 4721 sets of ten classes;
 (2) the lists of bounds and contradictions for the last 112 of these sets.  check126_last.py reads this file."""
import numpy as np,pickle,sys
from concurrent.futures import ProcessPoolExecutor
from orb10 import *
from tree import ALL,SPL,kernel,sites
bit=lambda X: (np.asarray(X)<0)@(1<<np.arange(18))
def order(X):
    """the canonical form of orb10.canon, and an order of the sites that gives it"""
    X=X.astype(int); n=len(X)//2; k=[ix[tuple(x[:6])] for x in X]; sp=[a[0] for a in k]; Yy=np.array([x[6:]*a[1] for x,a in zip(X,k)]); K=tuple(sp[::2]); m,G=reps(K); best=None; w=1<<np.arange(2*n); sw=np.array(list(itertools.product((0,1),repeat=n))); done=set()
    for g in G:
        q=[act[g][p] for p in K]; o=sorted(range(n),key=lambda r:q[r][0]); sg=tuple((r,q[r][1]) for r in o)
        if sg in done: continue
        done.add(sg); Z=np.array([[Yy[2*r]*e,Yy[2*r+1]*e] for r,e in sg]); r=np.array([[2*j+(s[j]^e) for j in range(n) for e in (0,1)] for s in sw]); b=(Z.reshape(2*n,12)<0)[r]; c0=(b*w[None,:,None]).sum(1).reshape(-1,4,3); c=np.sort(c0,2); t=(c[:,:,0]<<40)|(c[:,:,1]<<20)|c[:,:,2]; u=np.sort(t,1); i=min(range(len(u)),key=lambda j:tuple(u[j])); f=tuple(u[i].tolist())
        if best is None or f<best[0]: T=np.argsort(t[i],kind='stable'); best=f,list(g)+[6+3*a+int(b) for a in T for b in np.argsort(c0[i,a],kind='stable')]
    return (m,best[0]),best[1]
def maps(v):
    """for the members of one type: the order p of the sites with {x[p]}={first member}"""
    out=[]; Xs=[np.r_[X8(q),C[[l[1],l[2]]]] for q,l,_ in v]; O=[order(X) for X in Xs]; f=lambda X:sorted(tuple(x*x[0]) for x in X.astype(int).tolist() for x in [np.array(x)])
    for X,(k,p) in zip(Xs,O):
        assert k==O[0][0]; inv=np.argsort(O[0][1]); s=np.array(p)[inv]; assert f(X[:,s])==f(Xs[0]); out.append(s)
    return out
def logs(n):
    m,two,cert,L=pickle.load(open('last/%d.pkl'%n,'rb'))[:4]; assert m==n; K=kernel(two); S=sites(K); E=[(i,j) for i in S for j in S if i<j]+[(S[0],S[0])]; KK=K.T@K; p=[a for a in two if a>3][0]; rows=[]
    def small(Q):
        """Q=Q0+2 l K^T K, and Q0 has entries only for pairs of S"""
        o=next((i,j) for i in range(18) for j in range(18) if KK[i,j] and not (i in S and j in S and (i!=j or i==S[0]))); l=int(Q[o])//int(KK[o]); R=Q-l*KK; y=np.array([R[e] for e in E]); T=np.zeros((18,18),np.int64)
        for (i,j),t in zip(E,y): T[i,j]=T[j,i]=t
        assert (T==R).all(); return y
    for c,log in enumerate(L):
        for e in log:
            if e[0]=='max': h=e[5]*1000; assert h.denominator==1; rows.append((c,0,bit(ALL[e[4]]),int(h),small(e[6]),e[7]))
            elif e[0]=='light': rows+=[(c,1,bit(ALL[a]),0,[],[]) for a in e[5]]
            else: assert e[0]=='leaf'; rows.append((c,2,0,0,small(e[4]),e[5]))
    return bit(ALL[[two[p][0],two[p][1]]]),two[p][2],K,S,rows,[(bit(ALL[x]),bit(ALL[o]),Q,mu) for x,o,Q,mu in cert]
if __name__=='__main__':
    z=np.load(sys.argv[1]); O=pickle.load(open('five_orb.pkl','rb')); B=pickle.load(open('cert10.pkl','rb')); row={}
    for i,r in enumerate(z['ten'].tolist()): row[tuple(sorted(min(a,2**18-1-a) for a in r))]=i
    eight={tuple(sorted(min(a,2**18-1-a) for a in r)):i for i,r in enumerate(z['eight'].tolist())}; nrm=lambda b: np.minimum(b,2**18-1-b)
    with ProcessPoolExecutor(int(sys.argv[2])) as ex: M=list(ex.map(maps,O,chunksize=20)); G=list(ex.map(logs,range(112)))
    pairs=[];typ=[];per=[]
    for v,m in zip(O,M):
        t=row[tuple(sorted(nrm(bit(np.r_[X8(v[0][0]),C[[v[0][1][1],v[0][1][2]]]])).tolist()))]
        for (q,l,_),s in zip(v,m): pairs.append((eight[tuple(sorted(nrm(bit(X8(q))).tolist()))],*bit(C[[l[1],l[2]]]))); typ.append(t); per.append(s)
    last=[row[tuple(sorted(nrm(bit(np.r_[X8(q),C[[l[1],l[2]]]])).tolist()))] for q,l in B[2]]; assert sorted(last)==list(range(4609,4721))
    N=sum(len(g[4]) for g in G); e=max(len(r[4]) for g in G for r in g[4]); y=np.zeros((N,e),np.int64); mu=np.zeros((N,6),np.int64); head=np.zeros((N,5),np.int32); ker=np.zeros((112,max(len(g[2]) for g in G),18),np.int64); st=np.full((112,18),-1,np.int8); i=0; ce=[]
    for n,g in enumerate(G):
        ker[n,:len(g[2])]=g[2]; st[n,:len(g[3])]=g[3]; ce+=[(n,*c) for c in g[5]]
        for r in g[4]: head[i]=(n,*r[:4]); y[i,:len(r[4])]=r[4]; mu[i,:len(r[5])]=r[5]; i+=1
    small=lambda a: a.astype(next(t for t in (np.int8,np.int16,np.int32,np.int64) if abs(a).max()<=np.iinfo(t).max))
    np.savez_compressed('logs126.npz',pairs=np.array(pairs,np.int32),pair_type=np.array(typ,np.int16),pair_sites=np.array(per,np.int8),last=np.array(last,np.int16),fifth=np.array([g[0] for g in G],np.int32),low=np.array([g[1] for g in G],np.int16),kernel=small(ker),sites=st,entry=head,y=small(y),mu=small(mu),
        bound_set=np.array([c[0] for c in ce]),bound_class=np.array([c[1:3] for c in ce]),bound_Q=np.array([c[3] for c in ce]),bound_mu=np.array([c[4] for c in ce]))
    z=np.load('logs126.npz'); print({k:(z[k].shape,str(z[k].dtype)) for k in z})
