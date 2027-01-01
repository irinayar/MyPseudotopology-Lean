"""python check126_last.py certificates126.npz logs126.npz 4
Checks from these two data files alone, with integers and fractions only and without any search:
 (1) each of the 9698 pairs of a fifth split is mapped by a permutation of the sites to one of the 4721 sets of ten classes;
 (2) each of the last 112 sets is excluded in all six cases.
It imports no other program of this folder.  A pattern is an 18-bit number, bit i set for x_i=-1.  Unit of the weights: w=20v, so the probability is w/3400.
For a class x with weight w(x): 10 w(x)+sum of W(x,y)w(y) over the other classes <=1600."""
import numpy as np,sys,itertools
from fractions import Fraction as F
from multiprocessing import Pool
c=np.load(sys.argv[1]); z=np.load(sys.argv[2]); z={k:z[k] for k in z.files}; TEN=c['ten']; EIGHT=c['eight']; FULL=2**18-1
pat=lambda b:np.array([1-2*(int(b)>>i&1) for i in range(18)],np.int64)
Z=np.array([[1]*6+[1 if b//3==t else -1 for b in range(12)] for t in range(4)],np.int64)     # the four classes that are constant on the first six sites, w=100
ALL=np.array([[-1 if i in s else 1 for i in range(18)] for s in itertools.combinations(range(1,18),9)],np.int64); ALL=ALL[ALL[:,:6].sum(1)==0]; assert len(ALL)==9240
NUM=(ALL<0)@(1<<np.arange(18)); AT={int(b):i for i,b in enumerate(NUM)}; cls=lambda b: AT[int(b) if int(b) in AT else FULL-int(b)]
W=lambda g:(g*g-4)//32
PART=(ALL[:,:6]<0)@(1<<np.arange(6)); SPLITS=sorted(set(PART.tolist())); assert len(SPLITS)==10 and all((PART==p).sum()==924 for p in SPLITS)
H0=20*(180*np.eye(18,dtype=np.int64)-10)-100*Z.T@Z; CAP0=1600-100*W(ALL@Z.T).sum(1)
def form(Q,H): return sum(int(a)*int(b) for a,b in zip(Q.ravel(),H.ravel()))
def forced(K,x,y):
    """H-d(xx^T-yy^T)>=0 only for d=0?  For k in the kernel d((k.x)^2-(k.y)^2)<=0.  This product of two linear forms s,t takes both signs if they are independent.  If exactly one of them is 0, then k.x=+-k.y is not 0 for some k, and d=0"""
    s=[int(a) for a in K@(x+y)]; t=[int(a) for a in K@(x-y)]; return any(s[i]*t[j]!=s[j]*t[i] for i in range(len(s)) for j in range(i)) or any(s)!=any(t)
def one(n):
    R=[cls(b) for b in TEN[z['last'][n]]]; five=[cls(b) for b in z['fifth'][n]]; eight=[r for r in R if r not in five]; err=[]; assert len(eight)==8 and len(set(R))==10 and abs(int(ALL[five[0]]@ALL[five[1]]))==2
    known=[PART[r] for r in eight]; p5=int(PART[five[0]]); assert p5==PART[five[1]] and p5 not in known and len(set(known))==4 and all(known.count(p)==2 for p in known); rest=[p for p in SPLITS if p!=p5 and p not in known]; assert len(rest)==5
    w=W(ALL@ALL[R].T); cap8=CAP0-150*sum(W(ALL@ALL[r])*(np.arange(9240)!=r) for r in eight); H=H0-150*sum(np.outer(ALL[r],ALL[r]) for r in eight); lo=int(z['low'][n])
    K=z['kernel'][n].astype(np.int64); K=K[(K!=0).any(1)]; a,b=five; wa,wb=(W(ALL@ALL[r])*(np.arange(9240)!=r) for r in five)
    if lo==146:                                                                              # first: both weights of the fifth pair are at most 154, if they are at least 140
        seen=set()
        for s,(x,o),Q,mu in zip(z['bound_set'],z['bound_class'],z['bound_Q'],z['bound_mu']):
            if s!=n: continue
            x,o=cls(x),cls(o); assert {x,o}=={a,b} and (Q==Q.T).all() and abs(Q).max()<2**50 and min(mu)>=0; cap=cap8-140*W(ALL@ALL[o])*(np.arange(9240)!=o); q=((ALL@Q)*ALL).sum(1); q[x]-=2*10**6
            # the two classes of the fifth pair; then at most 15 more classes, none of them in these five splits
            low=F(-form(Q,H)-int(mu[0])*(2-1)-int(mu[1])*(17-1)); k=(H@K.T==0).all(0); out=(ALL@K[k].T!=0).any(1); g=int(q[o]); h=F(0) if out[o] else F(int(cap[o]),10); low+=min(g*140,g*h) if h>=140 else F(10**30)
            g=int(q[x]); h=F(0) if out[x] else max(F(int(cap[x]),10),F(0)); low+=min(F(0),g*h+int(mu[0])+int(mu[1]))
            for e in np.flatnonzero((q<0)&(cap>0)&~out):
                if PART[e] not in known and PART[e]!=p5: low+=min(F(0),F(int(cap[e]),10)*int(q[e])+int(mu[1]))
            if -low>2*10**6*154: err.append('fifth pair')
            seen.add(x)
        if seen!={a,b}: err.append('fifth pair')
    elif lo==150:
        H=H-150*(np.outer(ALL[a],ALL[a])+np.outer(ALL[b],ALL[b]))
        if not forced(K,ALL[a],ALL[b]): err.append('weights 7.5')
    else: assert lo==140
    assert (H@K.T==0).all()                                                                  # so a class x with k.x!=0 is not used
    cap=cap8-lo*np.maximum(wa,wb)-(300-lo)*np.minimum(wa,wb); dead=(ALL@K.T!=0).any(1); assert lo==150 or not (dead[a] or dead[b])
    act=[int(e) for e in np.flatnonzero((cap>0)&~dead) if PART[e] in rest]; A=ALL[act]; pos={e:i for i,e in enumerate(act)}; prt=[int(PART[e]) for e in act]
    S=[int(s) for s in z['sites'][n] if s>=0]; E=[(i,j) for i in S for j in S if i<j]+[(S[0],S[0])]; I=np.array([i for i,j in E]); J=np.array([j for i,j in E]); mult=np.where(I==J,1,2); mon=A[:,I]*A[:,J]*mult; Hv=H[I,J]*mult; fx=[(ALL[r][I]*ALL[r][J]*mult) for r in five]
    sel=np.flatnonzero(z['entry'][:,0]==n); tot=0
    # the splits in the lists are ordered by the three sites with the value 1 (one of them is the first site), in lexicographic order
    order=sorted(rest,key=lambda p:[i for i in range(6) if (p>>i&1)==0])
    for case in range(6):
        r=sel[z['entry'][sel,1]==case]; caps={order[case]:2} if case<5 else {p:3 for p in order}; keys=list(caps); up=[F(int(cap[e]),10) for e in act]; closed=False
        def low(y,mu,obj=None):
            assert min(mu)>=0 and abs(y).max()<2**50; q=[int(t) for t in mon@y]; l=F(-int(sum(int(s)*int(t) for s,t in zip(y,Hv))))-sum(int(mu[i])*caps[p] for i,p in enumerate(keys))-int(mu[len(keys)])*15; m={p:int(mu[i]) for i,p in enumerate(keys)}; m0=int(mu[len(keys)])
            if obj is not None: q[obj]-=2*10**6
            if lo!=150:
                for f,e in zip(fx,five): g=int(f@y); l+=min(g*lo,g*min(F(int(cap8[e]),10),F(300-lo)))
            for g,u,p in zip(q,up,prt):
                if g<0: l+=min(F(0),u*g+m.get(p,0)+m0)
            return l
        for i in r:
            _,_,kind,x,h=map(int,z['entry'][i]); assert not closed; tot+=1
            if kind==0:
                e=pos[cls(x)]
                if -low(z['y'][i].astype(np.int64)[:len(E)],z['mu'][i],e)>2*10**3*h: err.append('bound')
                up[e]=min(up[e],F(h,1000))
            elif kind==1:                                                                    # the split of x has exactly caps[p] classes with sum 300
                e=cls(x); p=int(PART[e])
                if e in pos:
                    u=sorted([t for t,s in zip(up,prt) if s==p])[::-1]
                    if up[pos[e]]+sum(u[:caps[p]-1])>=300: err.append('light')
                    up[pos[e]]=F(0)
            else:
                if low(z['y'][i].astype(np.int64)[:len(E)],z['mu'][i])<=0: err.append('end')
                closed=True
        if not closed: err.append('case %d not closed'%case)
    return lo,tot,err
def pairs():
    f=lambda M: sorted(min(int(b),FULL-int(b)) for b in M); bad=0; w=1<<np.arange(18); seen=set()
    for (i,x,y),t,p in zip(z['pairs'],z['pair_type'],z['pair_sites']):
        X=np.array([pat(b) for b in [*EIGHT[i],x,y]]); assert sorted(p)==list(range(18)); bad+=f((X[:,p]<0)@w)!=f(TEN[t]); seen.add((int(i),*f([x,y])))
    print('pairs',len(z['pairs']),'different',len(seen),'sets of eight classes',len(set(z['pairs'][:,0].tolist())),'types',len(set(z['pair_type'].tolist())),'of',len(TEN),'not mapped correctly',bad,flush=True)
if __name__=='__main__':
    pairs()
    with Pool(int(sys.argv[3]) if len(sys.argv)>3 else 4) as P: r=P.map(one,range(112),chunksize=1)
    print('sets',len(r),'entries',sum(x[1] for x in r),'accepted',sum(not x[2] for x in r),'lower bounds for the fifth pair',{l:sum(x[0]==l for x in r) for l in (150,146,140)}); print('not accepted',[(i,sorted(set(x[2]))) for i,x in enumerate(r) if x[2]][:20])
