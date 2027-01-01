# Search (floating point) for boundary laws with given numbers of patterns; the result is written with integer weights
# to pattern_numbers.json and is checked exactly by pattern_numbers.py.  Random linear programs; nothing here is used as a proof.
import numpy as np,itertools,json,time
from fractions import Fraction as Fr
from math import lcm
from scipy.optimize import linprog
def pats(n): return [c for c in itertools.combinations(range(n),n//2)]
def system(n,P):
    Y=np.array([[int(i in y) for i in range(n)] for y in P]); return np.array([Y[:,i]*Y[:,j] for i,j in itertools.combinations(range(n),2)])
def rational(A,p,lam):
    """positive rational solution of A q = lam near p, or None: free variables are rounded, the others are solved for"""
    m=A.shape[1]; M=[list(map(Fr,map(int,r)))+[lam] for r in A]; piv=[]; r=0
    for c in range(m):
        k=next((i for i in range(r,len(M)) if M[i][c]),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r]; a=M[r][c]; M[r]=[x/a for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]: f=M[i][c]; M[i]=[x-f*y for x,y in zip(M[i],M[r])]
        piv.append(c); r+=1
    if any(M[i][m] for i in range(r,len(M))): return None
    q=[None]*m
    for c in range(m):
        if c not in piv: q[c]=Fr(round(p[c]*5040),5040)
    for i,c in enumerate(piv): q[c]=M[i][m]-sum(M[i][d]*q[d] for d in range(m) if d not in piv)
    return q if min(q)>0 else None
out={}
for n,want in ((8,[14]+list(range(17,28))),(10,[18,22]+list(range(24,45)))):
    rng=np.random.default_rng(n); P=pats(n); A=system(n,P).astype(float); lam=Fr(n-2,4*(n-1)); b=np.full(len(A),float(lam)); t=time.time(); got={}; pool=[]
    cl=[k for k,y in enumerate(P) if 0 in y]; op={k:P.index(tuple(i for i in range(n) if i not in P[k])) for k in cl}
    E=np.array([[1 if i in P[k] else -1 for i in range(n)] for k in cl])
    def lp(w,I):
        s=linprog(w,A_eq=A[:,I],b_eq=b,bounds=(0,None),method='highs-ds')
        if s.status: return None
        p=np.zeros(len(P)); p[I]=s.x; return p
    def add(p):
        I=np.flatnonzero(p>1e-6); k=len(I)
        if k in got or k not in want: return
        q=rational(A[:,I].astype(int),p[I],lam)
        if q: d=lcm(*[x.denominator for x in q]); got[k]=[[''.join('1' if i in P[j] else '0' for i in range(n)),int(x*d)] for j,x in zip(I,q)]
    while len(got)<len(want) and time.time()-t<400:
        I=np.arange(len(P)); w=rng.random(len(P)); last=None
        if rng.random()<.5: I=np.sort(rng.choice(len(P),int(rng.integers(len(P)//3,len(P))),replace=False))
        for _ in range(12):
            p=lp(w[I],I)
            if p is None: break
            k=(p>1e-7).sum()
            if k==last: break
            last=k; w=1/(p+rng.choice([.003,.01,.03]))*(1+.3*rng.random(len(P)))
        if p is None: continue
        add(p); pool.append(p)
        # the same classes with other signs
        v=np.array([p[k]+p[op[k]] for k in cl]); J=np.flatnonzero(v>1e-7); Z=(E[J]*v[J][:,None]).T
        for _ in range(5):
            s=linprog(rng.normal(size=len(J))*(rng.random(len(J))<rng.random()),A_eq=Z,b_eq=np.zeros(n),bounds=(-1,1),method='highs-ds')
            if s.status==0:
                q=np.zeros(len(P))
                for d,j in zip(s.x,J): q[cl[j]]=v[j]*(1+d)/2; q[op[cl[j]]]=v[j]*(1-d)/2
                add(q); pool.append(q); add((q+p)/2)
        add((p+pool[rng.integers(len(pool))])/2)
    print(n,'found',sorted(got),'missing',[k for k in want if k not in got],round(time.time()-t),'seconds',flush=True)
    out[str(n)]={str(k):got[k] for k in sorted(got)}
# n(n-1)/2 patterns with independent equations
ind={}
for n in range(8,25,2):
    N=n*(n-1)//2; rng=np.random.default_rng(n)
    if n<=10: Y=pats(n)
    else:
        Y=set()
        while len(Y)<6*N: Y.add(tuple(sorted(map(int,rng.choice(n,n//2,replace=False)))))
    for _ in range(50):
        Q=sorted(Y); B=system(n,Q)
        s=linprog(rng.random(len(Q)),A_eq=B.astype(float),b_eq=np.full(N,(n-2)/(4*(n-1))),bounds=(0,None),method='highs-ds')
        if s.status==0 and (s.x>1e-9).sum()==N:
            ind[str(n)]=[''.join('1' if i in Q[j] else '0' for i in range(n)) for j in np.flatnonzero(s.x>1e-9)]; break
    print(n,N,'independent set',str(n) in ind,flush=True)
json.dump({'laws':out,'independent':ind},open('pattern_numbers.json','w'))
