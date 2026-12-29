# facts on patterns of largest mass, tested on laws found by linear programming; and small counting maxima
import numpy as np
from itertools import combinations, product
from scipy.optimize import linprog
rng=np.random.default_rng(1)
for n in (8,12):
    X=np.array([[1 if i in c else -1 for i in range(n)] for c in map(set,combinations(range(n),n//2))])
    P=list(combinations(range(n),2))
    A=np.vstack([np.ones(len(X)),X.T]+[X[:,i]*X[:,j] for i,j in P]); b=np.r_[1,np.zeros(n),-np.ones(len(P))/(n-1)]
    M=n/((n-1)*(n+4)); seen=set(); pairs=set(); eq=0; best=0; mc=0; ms=0; tight=0
    for t in range(60):
        k=rng.integers(1,2+n); c=np.zeros(len(X)); c[rng.choice(len(X),k,replace=False)]=-1
        if t%2:  # objective on a set with pairwise products 0 or -4
            S=[rng.integers(len(X))]
            for i in rng.permutation(len(X)):
                if all(X[i]@X[j] in(0,-4) for j in S): S.append(i)
            c=np.zeros(len(X)); c[S]=-1
        s=linprog(c,A_eq=A,b_eq=b,bounds=(0,None),method='highs-ds')
        p=s.x; best=max(best,p.max()); Z=[i for i in range(len(X)) if p[i]>M-1e-9]; D=[i for i in range(len(X)) if 1e-9<p[i]<=M-1e-9]
        for i,j in combinations(Z,2): pairs.add(int(X[i]@X[j]))
        cl=[]
        for i in Z:
            for C in cl:
                if X[C[0]]@X[i]==-4: C.append(i); break
            else: cl.append([i])
        mc=max(mc,len(cl)); ms=max([ms]+[len(C) for C in cl])
        for C in cl:
            for i,j in combinations(C,2):
                assert all(X[l]@X[i]==X[l]@X[j] for l in Z+D if l not in(i,j)); eq+=1
        # tight frame on N = vectors orthogonal to 1 and to all D
        B=np.vstack([np.ones(n)]+[X[l] for l in D]); u,sv,vt=np.linalg.svd(B); N=vt[(sv>1e-9).sum():]
        if len(N):
            Y=X[Z]@N.T; assert np.allclose(Y.T@Y,(n+4)*np.eye(len(N)),atol=1e-5); tight+=1
    print(n,'max mass/M',best/M,'products at cap',pairs,'classes',mc,'class size',ms,'equal-product checks',eq,'frame checks',tight)
def mx(k,pats): # largest total distance of k members choosing among patterns
    best=0
    def rec(i,ch,tot):
        nonlocal best
        if len(ch)==k: best=max(best,tot); return
        for a in range(i,len(pats)): rec(a,ch+[a],tot+sum(sum(x!=y for x,y in zip(pats[a],pats[b])) for b in ch))
    rec(0,[],0); return best
pm=lambda m,s:[x for x in product((1,-1),repeat=m) if sum(x)==s]
print('3 sites', {k:max(mx(k,pm(3,s)) for s in(1,-1,3,-3)) for k in(4,5,6)})
print('2 sites', {k:max(mx(k,pm(2,s)) for s in(0,2,-2)) for k in(4,5,6)})
print('5 sites', {k:max(mx(k,pm(5,s)) for s in(1,-1,3,-3,5,-5)) for k in(5,6)})
print('5 sites k=5, sum 1, 30 attained only with columns:')
from itertools import combinations_with_replacement as cw
print({tuple(sorted(map(sum,zip(*c)))) for c in cw(pm(5,1),5) if sum(sum(x!=y for x,y in zip(a,b)) for a,b in combinations(c,2))==30})
