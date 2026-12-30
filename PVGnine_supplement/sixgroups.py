"""The two groups of six patterns with x_i=x_j in Proposition 1.21 (iv).  Unit of probability: 1/170.
A law on 18 sites with exactly 29 patterns has sites i,j such that exactly six used patterns have x_i=x_j=1.  They have together the
probability 40, and every pattern has at most 8.  So any r of the six have together at least 40-8(6-r)=8r-8.
Write x.y = 4u-2 for two of the six patterns; u is one of -3..4.  By hand the sum of the 15 numbers u is at least 6.
Let f_x=(x.X+2)/4 for the random pattern X, and b_i=1 if X_i=1, b_i=0 otherwise.  For integers c_x, a, b, c the number
F = sum c_x f_x + a b_i + b b_j - c is an integer, so F(F-1)>=0, and
     sum_x v_x F(x)(F(x)-1) <= 170 E[F(F-1)]          (sum over the r patterns).
Further sum_z v_z W(x,z) = 80 for W(x,z)=((x.z)^2-4)/32.  A table is excluded if a combination of these inequalities and of v_x<=8 with
integer multipliers >=0 shows sum v_x < 8r-8.  The linear programs only propose the multipliers.  For r<6 only a=b=0 is used.
A table with r patterns is only tested if all its smaller tables are left.  usage: sixgroups.py [processes]"""
import os,sys; os.environ['OPENBLAS_NUM_THREADS']='1'
import itertools,time
import numpy as np
from collections import Counter
from multiprocessing import Pool
from scipy.optimize import linprog
PA={r:np.array(list(itertools.permutations(range(r)))) for r in range(1,7)}
CO={r:np.array(list(itertools.product((-1,0,1,2),repeat=r)),np.int64) for r in range(1,7)}
AB=[(a,b) for a in range(-3,4) for b in range(a,4)]; SC=10**7
WT=np.array([6,3,1,0,0,1,3,6])          # W for u=-3..4
def value(U,c,al,be,k):
    "the numbers F(x)(F(x)-1) for the patterns of the table, and 170 E[F(F-1)]"
    F=U.copy(); np.fill_diagonal(F,5); q=2*(int(c@(9*F+4)@c)+26*int(c.sum())*(al+be)+17*(al*al+be*be)+16*al*be); s=int(c.sum())+al+be; W=F@c+al+be-k
    return W*(W-1),(5*q-340*k*s+340*k*(k+1)-170*s)//2
def cuts(U,ab):
    r=len(U); C=CO[r]; F=U.copy(); np.fill_diagonal(F,5); q=((C@(9*F+4))*C).sum(1); s0=C.sum(1); V0=C@F; R=[];H=[]
    for al,be in ab:
        q2=q+26*s0*(al+be)+17*(al*al+be*be)+16*al*be; s=s0+al+be; V=V0+al+be; c0=(s-1)//2
        for d in (-1,0,1,2): c=c0+d; W=V-c[:,None]; T=W*(W-1); h=5*q2-170*c*s+170*c*(c+1)-85*s; k=T.sum(1)*8>h; R.append(T[k]); H.append(h[k])
    R.append(((4*F-2)**2-4)//32); H.append(np.full(r,80)); return np.concatenate(R),np.concatenate(H)
def bound(R,H,w):
    "integers: SC*sum v <= w.H + 8 sum t with t = max(0, SC - w.R)"
    a=[int(x) for x in w@R]; return sum(int(x)*int(y) for x,y in zip(w,H))+8*sum(max(0,SC-x) for x in a)
def test(a):
    "(excluded, proved upper bound for the sum)"
    U,ab=a; r=len(U); R,H=cuts(U,ab); need=8*r-8; act=np.argsort((H-R@np.full(r,7.))/(1+R.sum(1)))[:150]
    while 1:
        s=linprog(-np.ones(r),A_ub=R[act],b_ub=H[act],bounds=[(0,8)]*r,method='highs')
        if s.status!=0 or -s.fun<need-1e-6:
            if s.status==0: w=-s.ineqlin.marginals
            else: q=linprog(np.r_[H[act],np.full(r,8.)],A_ub=-np.c_[R[act].T,np.eye(r)],b_ub=-np.ones(r),bounds=[(0,10)]*(len(act)+r),method='highs'); w=q.x[:len(act)]
            w=np.maximum(np.rint(w*SC),0).astype(np.int64); k=w>0; b=bound(R[act][k],H[act][k],w[k]); return b<need*SC,b/SC
        v=R@s.x-H; w=np.nonzero(v>1e-6)[0]
        if not len(w): return False,-s.fun
        act=np.unique(np.r_[act,w[np.argsort(-v[w]/(1+R[w].sum(1)))[:100]]])
def look(D,r):
    i,j=np.triu_indices(r,1); T=np.zeros(8**len(i),bool); pw=8**np.arange(len(i))
    for U in D: p=PA[r]; T[(U[p[:,i],p[:,j]]+3)@pw]=True
    return T
def keys(K,r):
    "the same number exactly for isomorphic tables"
    i,j=np.triu_indices(r,1); pw=8**np.arange(len(i)); b=None
    for p in PA[r]: k=(K[:,p[i],p[j]]+3)@pw; b=k if b is None else np.minimum(b,k)
    return b
def grow(D,r,T):
    W=np.array(list(itertools.product(range(-3,5),repeat=r-1))); W=W[WT[W+3].sum(1)<=10]; S={}      # 8 sum_z W(x,z) <= 80
    for M in D:
        if r==6 and M.sum()//2<4: continue           # the average of sum u over the 5-tables is 2/3 of the sum for the 6-table
        X=W if r<6 else W[W.sum(1)+M.sum()//2>=6]
        for q in range(2,min(r-1,4)+1):
            i,j=np.triu_indices(q,1)
            for s in itertools.combinations(range(r-1),q-1):
                c=np.zeros(len(X),np.int64)
                for t,(a,b) in enumerate(zip(i,j)): c+=((X[:,s[a]] if b==q-1 else M[s[a],s[b]])+3)*8**t
                X=X[T[q][c]]
        if not len(X): continue
        K=np.zeros((len(X),r,r),np.int64); K[:,:-1,:-1]=M; K[:,-1,:-1]=X; K[:,:-1,-1]=X; k=keys(K,r); _,f=np.unique(k,return_index=True)
        for a in f: S.setdefault(int(k[a]),K[a])
    return S
def selfcheck():
    "170 E[F(F-1)] against the uniform law on all 48620 balanced patterns"
    B=np.array([[1 if l in s else -1 for l in range(18)] for s in map(set,itertools.combinations(range(18),9))],np.int64); g=np.random.default_rng(1)
    for _ in range(20):
        while 1:
            X=B[g.integers(len(B),size=6)]; X=X*X[:,:1]
            if (X[:,1]==1).all() and len(np.unique(X,axis=0))==6: break
        U=(X@X.T+2)//4; c=g.integers(-1,3,6); al,be,k=(int(x) for x in g.integers(-3,4,3)); T,h=value(U,c,al,be,k); F=((B@X.T+2)//4)@c+al*(B[:,0]>0)+be*(B[:,1]>0)-k
        assert 170*int((F*(F-1)).sum())==h*len(B); Fx=((X@X.T+2)//4)@c+al+be-k; assert (Fx*(Fx-1)==T).all()
    print('formula for the mean: equal in 20 random cases')
if __name__=='__main__':
    np_=int(sys.argv[1]) if len(sys.argv)>1 else 8; t0=time.time(); selfcheck(); D={1:[np.zeros((1,1),np.int64)]}; T={}
    with Pool(np_) as p:
        for r in range(2,7):
            S=grow(D[r-1],r,T); k=sorted(S); L=[S[a] for a in k]; n0=len(L)
            for ab in ([(0,0)],AB) if r==6 else ([(0,0)],):
                v=p.map(test,[(U,ab) for U in L],chunksize=16); ex=[x for e,x in v if e]; n=len(L); L=[U for U,(e,x) in zip(L,v) if not e]
                print(r,'patterns:',n,'tables,',len(ex),'excluded'+(f' (largest proved bound {max(ex):.5f}, needed {8*r-8})' if ex else '')+',',len(L),'left'+(' with the sites i,j' if len(ab)>1 else ''),'time',round(time.time()-t0),flush=True)
            D[r]=L
            if r<5: T[r]=look(L,r)
    i,j=np.triu_indices(6,1); print('sum of u:',sorted(Counter(int(U.sum()//2) for U in L).items())); print('products that occur:',sorted({4*int(a)-2 for U in L for a in U[i,j]}))
    print('pairs with a positive product:',sorted(Counter(int((U[i,j]>0).sum()) for U in L).items()))
    with open('grouptables.txt','w') as f:
        f.write('The tables that are left. The numbers u=(x.y+2)/4 for the pairs 12 13 14 15 16 23 24 25 26 34 35 36 45 46 56\n')
        for U in L: f.write(' '.join(map(str,U[i,j]))+'\n')
