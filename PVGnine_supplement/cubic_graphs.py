"""Checks for the proposition on laws with n+10 patterns (n divisible by 4) in the section "Small supports" of PVGnine.
python cubic_graphs.py      (needs numpy, about ten seconds)
A graph is given by h sets of three columns; every column belongs to three sets."""
import itertools, math, random
from fractions import Fraction as Q
import numpy as np
def canon(rows, h):
    "canonical form under permutations of the rows and of the columns, and the number of automorphisms"
    nr=len(rows); N=nr+h; A=[set() for _ in range(N)]
    for i,r in enumerate(rows):
        for j in r: A[i].add(nr+j); A[nr+j].add(i)
    def refine(c):
        while True:
            k=[(c[v],tuple(sorted(c[w] for w in A[v]))) for v in range(N)]; m={a:i for i,a in enumerate(sorted(set(k)))}; n=[m[a] for a in k]
            if len(set(n))==len(set(c)): return n
            c=n
    best=[None,0]
    def go(c):
        c=refine(c); cl={}
        for v in range(N): cl.setdefault(c[v],[]).append(v)
        big=[a for a in sorted(cl) if len(cl[a])>1]
        if not big:
            f=tuple(sorted((c[v],)+tuple(sorted(c[w] for w in A[v])) for v in range(nr)))
            if best[0] is None or f<best[0]: best[:]=[f,1]
            elif f==best[0]: best[1]+=1
            return
        a=min(big,key=lambda a:len(cl[a]))
        for v in cl[a]: d=[2*x for x in c]; d[v]-=1; go(d)
    go([0]*nr+[1]*h); return best
def graphs(h):
    L=[[]]
    for r in range(h):
        seen={}
        for M in L:
            s=[sum(j in a for a in M) for j in range(h)]
            for c in itertools.combinations(range(h),3):
                if any(s[j]>=3 for j in c): continue
                t=s[:]
                for j in c: t[j]+=1
                if any(3-x>h-r-1 for x in t): continue
                X=M+[frozenset(c)]; seen.setdefault(canon(X,h)[0],X)
        L=list(seen.values())
    return L
def count(h):
    "number of matrices with entries 0 and 1 and with three 1 in every row and column, counted row by row"
    D={(0,0,h):1}   # numbers of columns that still need 1, 2, 3
    for _ in range(h):
        E={}
        for (a,b,c),w in D.items():
            for i in range(4):
                for j in range(4-i):
                    k=3-i-j
                    if i<=a and j<=b and k<=c:
                        key=(a-i+j,b-j+k,c-k); E[key]=E.get(key,0)+w*math.comb(a,i)*math.comb(b,j)*math.comb(c,k)
        D=E
    return D[0,0,0]
def matrix(g,h): return np.array([[int(j in r) for j in range(h)] for r in g])
for h in (4,5,6,7,8):
    L=graphs(h); total=sum(Q(math.factorial(h)**2,canon(g,h)[1]) for g in L); assert total==count(h)
    free=[]; other=[]; rows=[]
    for g in L:
        N=matrix(g,h); K=N@N.T; k33=sum(1 for i in range(h) if (K[i]==3).sum()==3); norm=float(np.linalg.svd(N.astype(float),compute_uv=False).sum())
        q=int((K*K).sum())-9*h; (other if k33 else free).append(round(norm,4))
        if not k33: assert 3*q<=38*h; rows.append(q)
    print(f'h={h}: {len(L)} graphs, {total} matrices counted in two ways; least sum of singular values: with a part K33 {min(other,default=None)}, without {min(free,default=None)} ({len(free)} graphs); largest sum of m^2 without K33: {max(rows,default=None)}')
    if h==8: assert min(free)>10.6 and min(other)>9.9999
# the trace formula and the bound, for all graphs with h=8 and for random graphs
def check(N):
    h=len(N); n=2*h; s=n+10; E=np.zeros((n,n)); E[:h,h:]=1-2*N; E[h:,:h]=E[:h,h:].T
    G=-2*np.ones((n,n))+2*E; np.fill_diagonal(G,s); assert abs(G.sum(0)).max()<1e-9
    B=(n*np.eye(n)-np.ones((n,n)))/(n-1); D=B-G/s; U,sv,V=np.linalg.svd(N.astype(float))
    if abs(U[:,0]-U[0,0]).max()>1e-6: return None        # not connected: the first singular vector is not the constant one
    W=[np.r_[np.ones(h),-np.ones(h)]/math.sqrt(n)]+[np.r_[U[:,i],V[i]]/math.sqrt(2) for i in range(1,h)]; W=np.array(W).T
    t=float(np.trace(W.T@D@W)); f=((n-2)*(n-12)+sum(4*(n-1)*x-(n-12) for x in sv[1:]))/(s*(n-1)); assert abs(t-f)<1e-9
    bound=t/n; need=(3*n+8)/(2*(n-1)*s); assert (bound>=need-1e-12)==(sv.sum()>=(n+24)/4-1e-9); return bound-need
d=[check(matrix(g,8)) for g in graphs(8)]; d=[x for x in d if x is not None]; print('n=16: trace bound minus 14/195 for',len(d),'connected graphs, least',round(min(d),5)); assert min(d)>0
random.seed(1)
for h in (10,12,14,16):
    m=0; worst=9
    while m<200:
        p=[random.sample(range(h),h) for _ in range(3)]
        if any(len({q[i] for q in p})<3 for i in range(h)): continue
        N=np.zeros((h,h),int)
        for q in p: N[range(h),q]=1
        x=check(N)
        if x is not None: m+=1; worst=min(worst,x)
    print(f'n={2*h}: 200 random connected graphs, trace bound minus {Q(3*2*h+8,2*(2*h-1)*(2*h+10))}: least {worst:.5f}'); assert worst>0
# the law on 16 sites
H8=[[(-1)**bin(a&b).count('1') for a in range(8)] for b in range(8)]
chi=lambda a:0 if a%11==0 else 1 if pow(a%11,5,11)==1 else -1
H12=[[1]*12]+[[-1]+[chi(i-j) if i!=j else 1 for j in range(11)] for i in range(11)]
if any(sum(a*b for a,b in zip(H12[i],H12[j])) for i in range(12) for j in range(i)): H12=[[1]*12]+[[1]+[chi(i-j) if i!=j else -1 for j in range(11)] for i in range(11)]
assert all(sum(a*b for a,b in zip(H12[i],H12[j]))==(12 if i==j else 0) for i in range(12) for j in range(12))
law={}
for k in range(12): u=tuple(H12[i][k] for i in range(1,9)); law[u+tuple(-a for a in u)]=Q(8,15)/12
for v in H8[1:]:
    for e in (1,-1): w=tuple(e*a for a in v); law[w+w]=Q(7,15)/14
assert len(law)==26 and sum(law.values())==1 and all(sum(x)==0 for x in law)
assert all(sum(p*x[i] for x,p in law.items())==0 for i in range(16)) and all(sum(p*x[i]*x[j] for x,p in law.items())==Q(-1,15) for i in range(16) for j in range(i))
print('law on 16 sites with 26 patterns: distance from the uniform law',sum(abs(p-Q(1,26)) for p in law.values())/2)
# finite list of orders 2^a 12^b: ratio of consecutive ones
for top in (10**6,10**30,10**200):
    O=sorted(2**a*12**b for a in range(700) for b in range(200) if 2**a*12**b<top*10**9); r=max(math.exp(math.log(y)-math.log(x)) for x,y in zip(O,O[1:]) if x>=top); print(f'consecutive orders 2^a 12^b above 10^{len(str(top))-1}: ratio at most {r:.4f}')
