"""python reader.py ten 10   or   python reader.py last 10
Reads the certificates for the sets of ten classes.  It does not search and does not use linear programs.  Weights are v=20*170*probability, so v<=160; numbers are integers or fractions.
A state consists of: chosen classes with lower bounds, the exact numbers of classes in some splits, and proven upper bounds (hi)."""
import numpy as np,itertools,sys,pickle
from fractions import Fraction as F
from concurrent.futures import ProcessPoolExecutor
A=[[1,1]+[1 if j==k else -1 for j in range(4)] for k in range(4)]+[[1,-1]+[1 if j in c else -1 for j in range(4)] for c in itertools.combinations(range(4),2)]
HALF=[[-1 if i in c else 1 for i in range(12)] for c in itertools.combinations(range(12),6)]
Zc=np.array([[1]*6+[1 if b//3==t else -1 for b in range(12)] for t in range(4)],np.int64)
def classes(bits):
    Y=np.array([[1-2*(int(b)>>i&1) for i in range(12)] for b in bits],np.int64); assert sorted(map(tuple,Y.tolist()))==sorted(map(tuple,HALF)); return np.concatenate([np.c_[np.tile(np.array(a,np.int64),(924,1)),Y] for a in A])
X=classes(np.load('eight.npz')['bits']); PAIRS=np.load('eight.npz')['P']
def wt(g): r=g*g-4; assert (r%32==0).all(); return r//32
SZ=100*wt(X@Zc.T).sum(1); RHS=20*(180*np.eye(18,dtype=np.int64)-10)-100*Zc.T@Zc; OV={}
def ov(c):
    if c not in OV: w=wt(X@X[c]); w[c]=0; OV[c]=w
    return OV[c]
class Reader:
    def __init__(s,two,total):
        s.two=two; s.total=total; s.err=[]; s.n=0; s.base=SZ.copy(); s.pair={}
        for p,(a,b,w) in two.items():
            assert a//924==p==b//924 and a!=b and abs(int(X[a]@X[b]))==2; s.base=s.base+w*np.maximum(ov(a),ov(b))+(300-w)*np.minimum(ov(a),ov(b)); s.pair[a]=s.pair[b]=(w,300-w)
        H=RHS.copy()
        for a,b,w in two.values():
            if w==150: H=H-150*(np.outer(X[a],X[a])+np.outer(X[b],X[b]))
        import sympy
        K=[]
        for v in sympy.Matrix((H//10).tolist()).nullspace(): l=sympy.ilcm(*[t.q for t in v]); K.append([int(t*l) for t in v])
        K=np.array(K,dtype=np.int64).reshape(-1,18); assert (H@K.T==0).all(); s.out=(X@K.T!=0).any(1)       # sum of v (k.x)^2 = k^T H k = 0: these classes are not used
        for a,(l,h) in s.pair.items():
            if l==h: s.out[a]=False      # already subtracted from H
            assert not s.out[a]
    def upper(s,ch,hi):
        """10*upper bound as an integer array for the bound by sum W v<=80 and dict hi of fractions"""
        t=s.base
        for c,w in ch.items(): t=t+w*ov(c)
        return 1600-t
    def u(s,c,t,hi):
        r=F(int(t[c]),10)
        if c in hi: r=min(r,hi[c])
        if c in s.pair: r=min(r,F(s.pair[c][1]))
        if s.out[c]: r=F(0)
        return max(r,F(0))
    def low(s,ch,caps,hi,Q,mu,obj=None):
        """least possible value of <Q,sum v xx^T-RHS>+sum mu (number of classes-cap) [-2*10^6 v(obj)]"""
        t=s.upper(ch,hi); Q=np.asarray(Q); mu=[int(m) for m in mu]; assert (Q==Q.T).all() and int(abs(Q).max())<2**50 and min(mu)>=0 and len(mu)==len(caps)+1
        q=((X@Q)*X).sum(1); r=F(-sum(int(a)*int(b) for a,b in zip(Q.ravel(),RHS.ravel()))); mup=dict(zip(caps,mu)); used={p:sum(c//924==p for c in ch) for p in range(10)}; free=np.ones(9240,bool)
        for p,m in mup.items(): r-=m*(caps[p]-used[p])
        r-=mu[-1]*(s.total-len(ch))
        if obj is not None: q[obj]-=2*10**6
        for p in range(10):
            if p in s.two or (p in caps and used[p]==caps[p]): free[924*p:924*p+924]=False
        for c in ch: free[c]=False
        for c,(l,h) in s.pair.items(): g=int(q[c]); r+=min(g*l,g*h) if l==h else min(g*l,g*s.u(c,t,hi))
        for c,l in ch.items():
            g=int(q[c]); h=s.u(c,t,hi)
            if h<l: return F(1)
            r+=min(g*l,g*h)
        free&=(q<0)&(t>0)&~s.out
        for c in np.flatnonzero(free): c=int(c); r+=min(F(0),s.u(c,t,hi)*int(q[c])+mup.get(c//924,0)+mu[-1])
        return r
    def bound(s,ch,hi): t=s.upper(ch,hi); return any(s.u(c,t,hi)<l for c,l in ch.items()) or any(s.u(c,t,hi)<l for c,(l,h) in s.pair.items())
    def tree(s,log,ch,caps,hi):
        """log: iterator over the entries"""
        hi=dict(hi)
        while True:
            e=next(log); s.n+=1; k=e[0]; assert e[1]==ch and e[2]==caps,'state'
            if k=='max':
                a,h,Q,mu=e[4:]
                if a in ch or -s.low(ch,caps,hi,Q,mu,a)>2*10**6*h: s.err.append('max')
                hi[a]=min(h,hi.get(a,h)); continue
            if k=='light':
                p,L=e[4:]; assert not ch; t=s.upper(ch,hi); v={c:s.u(c,t,hi) for c in range(924*p,924*p+924) if t[c]>0 and not s.out[c]}; top=sum(sorted(v.values())[::-1][:caps[p]-1])
                for a in L:
                    if v.get(a,F(0))+top>=300: s.err.append('light')
                    hi[a]=F(0)
                continue
            if k=='leaf':
                if s.low(ch,caps,hi,e[4],e[5])<=0: s.err.append('leaf')
                return
            assert 0,k
def whole(two,log,which):
    r=Reader(two,15); op=[p for p in range(10) if p not in two]; it=iter(log); st=[{p:2} for p in op]+[{p:3 for p in op}]
    try:
        r.tree(it,{},st[which],{})
        if next(it,None) is not None: r.err.append('rest')
    except StopIteration: r.err.append('incomplete')
    except AssertionError as e: r.err.append('assert '+str(e))
    return r.n,r.err
def base(q): return {k:(924*k+int(PAIRS[q[k]][0]),924*k+int(PAIRS[q[k]][1]),150) for k in range(4)}
def last(a):
    """one of the types that are left: the fifth pair (weights 15/2, or v and 15-v with 7<=v<=8, or 7.3<=v<=7.7 with two certificates), and the six cases"""
    n,(q,l)=a; m,two,cert,logs=pickle.load(open('last/%d.pkl'%n,'rb'))[:4]; e=[]; p=4+l[0]; a,b=3696+l[1],3696+l[2]; lo=two[p][2]; assert m==n and two=={**base(q),p:(a,b,lo)} and len(logs)==6
    if lo==150:
        # R(d)=R-d(xx^T-x'x'^T)>=0 forces d=0: k in ker R gives d(k.x-k.x')(k.x+k.x')<=0, and R(d)k=0 if this product is 0
        import sympy
        H=RHS.copy()
        for x,y,w in two.values(): H=H-150*(np.outer(X[x],X[x])+np.outer(X[y],X[y]))
        N=sympy.Matrix((H//10).tolist()).nullspace(); s=[sum(v[i]*int(X[a][i]+X[b][i]) for i in range(18)) for v in N]; t=[sum(v[i]*int(X[a][i]-X[b][i]) for i in range(18)) for v in N]
        ind=any(s[i]*t[j]!=s[j]*t[i] for i in range(len(N)) for j in range(i))
        if not ind and any(s)==any(t): e.append('weight not forced')
    elif lo==146:
        r=Reader(base(q),17); assert sorted(c[:2] for c in cert)==sorted([(a,b),(b,a)])
        for x,o,Q,mu in cert:
            if -r.low({o:140},{p:2},{},Q,mu,x)>2*10**6*154: e.append('pair')
    else: assert lo==140
    k=0
    for w in range(6): r=whole(two,logs[w],w); k+=r[0]; e+=r[1]
    return 'last',(n,lo),k,e
def j10(a):
    (q,l),(k,ok,Q,mu)=a; r=Reader(base(q),17); ch={3696+l[1]:140,3696+l[2]:140}; assert ch and abs(int(X[3696+l[1]]@X[3696+l[2]]))==2
    if k=='bound': return '10',0,1,[] if r.bound(ch,{}) else ['bound']
    return '10',0,1,[] if r.low(ch,{4+l[0]:2},{},Q,mu)>0 else ['leaf']
def alltypes():
    """every pair kept by exact5.py belongs to exactly one type, and every type has a certificate"""
    A_,r,B=pickle.load(open('cert10.pkl','rb')); O=pickle.load(open('five_orb.pkl','rb')); D=pickle.load(open('fifth.pkl','rb')); f=lambda q,l:(tuple(int(a) for a in q),tuple(int(a) for a in l[:3]))
    new={f(q,l) for q,L in D for l in L}; old=[f(q,l) for v in O for q,l,_ in v]; assert len(old)==len(set(old)) and set(old)==new; first=[f(v[0][0],v[0][1]) for v in O]; assert sorted(first)==sorted([f(*a) for a in A_]+[f(*b) for b in B]) and len(r)==len(A_)
    print('pairs',len(new),'types',len(O),'with one certificate',len(A_),'others',len(B)); return A_,r,B
if __name__=='__main__':
    from collections import Counter
    what=sys.argv[1]; A_,r,B=alltypes()
    if what=='ten': f=j10; J=list(zip(A_,r))
    if what=='last': f=last; J=list(enumerate(B))
    with ProcessPoolExecutor(int(sys.argv[2])) as ex: R=list(ex.map(f,J,chunksize=1 if what=='last' else 20))
    print(what,'items',len(R),'entries',sum(x[2] for x in R),'accepted',sum(not x[3] for x in R)); print('not accepted',[(x[1],dict(Counter(x[3]))) for x in R if x[3]][:50])
    if what=='last': print('least weight of the fifth pair (units 1/20)',Counter(x[1][1] for x in R))
