"""Separate test of symmetry30.py, with a different calculation. Usage: symmetry30_check.py n p c
A balanced law on n sites with E(x_i x_j)=-1/(n-1), invariant under a permutation with c cycles of length p (p an odd prime) and
phi=n-pc fixed sites. m=c+phi orbits of sites, m orbits of classes. The vectors of the sums over the orbits, scaled, have a Gram
matrix n(I-vv^T) with |v|=1 if the total weight is n-1. So for different i,j,l: M_i(d_ii+|d_ij d_il/d_jl|)=np for the weight M_i of orbit i,
where d is p times the product. All products can be made <=0 by signs. Every solution is tested in the original equations."""
import sys,time
from fractions import Fraction as F
from itertools import product
n,p,c=map(int,sys.argv[1:4]); phi=n-p*c; m=c+phi; t0=time.time()
T=[a+z for a in product(range(-p,p+1,2),repeat=c) for z in product((1,-1),repeat=phi) if sum(a)+sum(z)==0]
d=[[sum(s[i]*t[i] for i in range(c))+p*sum(s[i]*t[i] for i in range(c,m)) for t in T] for s in T]
N=len(T); zero=sum(v==0 for r in d for v in r)
print('n,p,c',n,p,c,'signed types',N,'products 0:',zero); nodes=0; res=set()
def test(S,M):
    for i in range(m):
        for j in range(m):
            a,b=(p if i<c else 1),(p if j<c else 1)
            if sum(w*T[s][i]*T[s][j] for s,w in zip(S,M))!=(n*a if i==j else 0)-a*b: return False
    return sum(M)==n-1
def rec(S,q,cand):
    global nodes; nodes+=1
    if len(S)==m:
        if m==2: return
        M=[F(n*p)/(d[s][s]+x) for s,x in zip(S,q)]
        if test(S,M): res.add(tuple(sorted((max(T[s],tuple(-v for v in T[s])),w) for s,w in zip(S,M))))
        return
    for k,t in enumerate(cand):
        if len(S)<2: q2=None
        else:
            v=[F(-d[t][S[i]]*d[t][S[j]],d[S[i]][S[j]]) for i in range(len(S)) for j in range(i)]
            if any(x!=v[0] for x in v): continue
            ok=True; q2=[]
            for i in range(len(S)):
                w=[F(-d[S[i]][t]*d[S[i]][S[j]],d[t][S[j]]) for j in range(len(S)) if j!=i]
                if any(x!=w[0] for x in w) or (q and w[0]!=q[i]): ok=False; break
                q2.append(w[0])
            if not ok: continue
            q2.append(v[0])
        rec(S+[t],q2,[u for u in cand[k+1:] if d[t][u]<0])
if zero==0:
    rec([],None,list(range(N)))
    print('steps',nodes,'solutions',len(res),'%.0f s'%(time.time()-t0))
    for r in sorted(res)[:3]: print([(t,str(w)) for t,w in r])
