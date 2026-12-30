"""Laws with 29 classes on 18 sites: a symmetry of order 2 with exactly three transpositions.  Units 1/170.
Column of a pair {x, sigma x}: y_i = half the difference of x on the i-th transposition (0 if x is constant there), a_i = the constant value.
Exact relations for the total weights M_j of the pairs and w_f of the fixed classes (all positive, sum 170):
  sum_j M_j y_ji y_jk = 90 (i = k) or 0;   sum over the columns that are constant on i and on k of weight*a_i*a_k = -10;
  for a column c with n nonzero y_i:  sum_d weight_d U_cd^2 = 3240 - 360 n,  where U is the product over the 18 sites without the part of the
  transpositions; U_cc = 18 - 2n, and U_cd is 2 modulo 4 if y_c.y_d is even and 0 modulo 4 if it is odd, so U^2 >= 4 or >= 0.
Every rejection has integer multipliers: lam (any sign, equations), mu >= 0 (inequalities) with lam*A+mu*B >= 0 and lam*a+mu*b < 0."""
import itertools
import numpy as np
from collections import Counter
from scipy.optimize import linprog
Y=[y for y in itertools.product((0,1,-1),repeat=3) if any(y) and [v for v in y if v][0]==1]; Y.sort(key=lambda y:-sum(map(abs,y))); Y=np.array(Y); m=len(Y); n=abs(Y).sum(1); G=Y@Y.T
assert m==13
def refuted(A,a,B,b):
    """A w = a, B w <= b, w >= 0 with integer data; the first equation is sum w = 170.  True only with a checked certificate."""
    A=np.array(A,dtype=np.int64); B=np.array(B,dtype=np.int64); a=np.array(a,dtype=np.int64); b=np.array(b,dtype=np.int64)
    assert (A[0]==1).all() and a[0]==170
    M=np.r_[A,B].T.astype(float); c=np.r_[a,b].astype(float); k=len(A)
    r=linprog(c,A_ub=-M,b_ub=np.zeros(len(M)),bounds=[(-1,1)]*k+[(0,1)]*len(B),method='highs')
    if r.status!=0 or r.fun>-1e-7: return False
    for s in (10**3,10**5,10**7):
        z=[int(round(v*s)) for v in r.x]; lam,mu=z[:k],[max(0,v) for v in z[k:]]
        t=[sum(l*int(v) for l,v in zip(lam,A[:,q]))+sum(l*int(v) for l,v in zip(mu,B[:,q])) for q in range(A.shape[1])]
        e=max(0,-min(t))                                                   # add e times the equation sum w = 170
        if sum(l*int(v) for l,v in zip(lam,a))+sum(l*int(v) for l,v in zip(mu,b))+170*e<0: return True
    return False
def numbers_open(N):
    """Weights W_q of the types and W_0 of all fixed classes together."""
    I=[q for q in range(m) if N[q]]; b0=29-2*sum(N); K=len(I)+1
    A=[[1]*K]; a=[170]
    for i in range(3): A.append([int(Y[q,i]**2) for q in I]+[0]); a.append(90)
    for i,j in ((0,1),(0,2),(1,2)): A.append([int(Y[q,i]*Y[q,j]) for q in I]+[0]); a.append(0)
    B=[[0]*len(I)+[1]]; b=[8*b0]
    for s,q in enumerate(I):                                               # sum of the relations of the N[q] pairs of this type
        r=[N[q]*(0 if G[q,p]%2 else 4) for p in I]+[4*N[q]]; r[s]=(18-2*int(n[q]))**2+(N[q]-1)*(0 if n[q]%2 else 4)
        B.append(r); b.append(N[q]*(3240-360*int(n[q])))
    return not refuted(A,a,B,b)
idx={tuple(y):i for i,y in enumerate(Y.tolist())}
def ix(v): f=[x for x in v if x][0]; return idx[tuple(f*x for x in v)]
SY=np.array([[ix([s[i]*y[p[i]] for i in range(3)]) for y in Y.tolist()] for p in itertools.permutations(range(3)) for s in itertools.product((1,-1),repeat=3)])
def numbers():
    """All N up to symmetry: every transposition is nonconstant on 6, 7 or 8 pairs, the inner products of the rows of y are at most 2, at most 14 pairs."""
    seen=set(); T3=[i for i in range(m) if n[i]==3]; PQ=[]
    for i,j in ((0,1),(0,2),(1,2)): v=[0]*3; v[i]=v[j]=1; w=v[:]; w[j]=-1; PQ.append((i,j,ix(v),ix(w)))
    S1=[ix([int(i==k) for i in range(3)]) for k in range(3)]
    for x in itertools.product(range(9),repeat=4):
        s=sum(x)
        if s>8: continue
        opt=[[(p,q) for p in range(9-s) for q in range(9-s-p) if abs(p-q+sum(x[a]*int(Y[T3[a],i]*Y[T3[a],j]) for a in range(4)))<=2] for i,j,_,_ in PQ]
        for o in itertools.product(*opt):
            z=[sum(v) for v in o]; c=(s+z[0]+z[1],s+z[0]+z[2],s+z[1]+z[2])
            if max(c)>8: continue
            for e in itertools.product(*[range(max(0,6-v),9-v) for v in c]):
                if s+sum(z)+sum(e)>14: continue
                # M_j <= 10, 160/13, 160/11 for n = 1, 2, 3; the sum on every transposition is 90 (multiplied by 143)
                if any(2080*s+1760*(c[k]-s)+1430*e[k]<90*143 for k in range(3)): continue
                N=np.zeros(m,int); N[T3]=x; N[S1]=e
                for (_,_,p,q),v in zip(PQ,o): N[p],N[q]=v
                seen.add(max(map(tuple,N[SY].tolist())))
    return sorted(seen)
FT=[(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)]
def tables(N):
    pre=[]
    for q in range(m):
        z=[i for i in range(3) if Y[q,i]==0]; op=[]
        for e in ((1,-1) if len(z)==2 else (1,)):
            a=[0]*3
            if z: a[z[0]]=1
            if len(z)==2: a[z[1]]=e
            op.append((tuple(Y[q].tolist()),tuple(a)))
        pre.append(list(itertools.combinations_with_replacement(op,N[q])))
    return {canon([c for r in o for c in r],F) for o in itertools.product(*pre) for F in itertools.combinations_with_replacement(FT,29-2*sum(N))}
def canon(O,F):
    best=None
    for p in itertools.permutations(range(3)):
        for s in itertools.product((1,-1),repeat=3):
            o=[]
            for y,a in O:
                y=[s[i]*y[p[i]] for i in range(3)]; a=[a[p[i]] for i in range(3)]; e=[v for v in y if v][0]; f=[v for v in a if v]; f=f[0] if f else 1
                o.append((tuple(e*v for v in y),tuple(f*v for v in a)))
            g=[tuple(f[p[0]]*f[p[i]] for i in range(3)) for f in F]; k=(tuple(sorted(o)),tuple(sorted(g)))
            if best is None or k<best: best=k
    return best
def table_open(t):
    O,F=t; y=np.array([o[0] for o in O]+[(0,0,0)]*len(F)); a=np.array([o[1] for o in O]+list(F)); w=[2]*len(O)+[1]*len(F); K=len(w)
    C=[int((w*a[:,i]*a[:,j]).sum()) for i,j in ((0,1),(0,2),(1,2))]        # entries of C for two sites of different transpositions
    if any(c not in (-3,1,-1) for c in C) or sum(c==-1 for c in C) not in (0,2): return 'C'
    A=[[1]*K]; b=[170]
    for i in range(3): A.append((y[:,i]**2).tolist()); b.append(90)
    for i,j in ((0,1),(0,2),(1,2)): A+=[(y[:,i]*y[:,j]).tolist(),(a[:,i]*a[:,j]).tolist()]; b+=[0,-10]
    B=[]; h=[]; g=y@y.T; k=abs(y).sum(1)
    for c in range(K): r=[0 if g[c,d]%2 else 4 for d in range(K)]; r[c]=(18-2*int(k[c]))**2; B.append(r); h.append(3240-360*int(k[c]))
    return 'weights' if refuted(A,b,B,h) else 'open'
if __name__=='__main__':
    L=numbers(); print('types',Y.tolist()); print('vectors of the numbers of the types, up to symmetry',len(L),flush=True)
    R=[N for N in L if numbers_open(N)]; print('without a certificate',len(R),flush=True)
    for N in R:
        assert all((np.array(N)[Y[:,i]!=0]).sum()==8 for i in range(3))    # so the entry of C inside every transposition is -3
        assert all((np.array(N)*Y[:,i]*Y[:,j]).sum()==0 for i,j in ((0,1),(0,2),(1,2)))    # so C has one entry for every two transpositions
        T=sorted(tables(N)); H=[table_open(t) for t in T]; print(N,'tables',len(T),dict(sorted(Counter(H).items())))
        for t,h in zip(T,H):
            if h=='open': print('   open: fixed classes',dict(Counter(t[1])))
