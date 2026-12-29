# n=4v sites, exactly n+7 patterns: the possible block matrices C (rows = blocks of one part, columns = blocks of the other)
from fractions import Fraction as F
from itertools import product,combinations_with_replacement
import time
t0=time.time()
def psd(M):
    M=[r[:] for r in M]; n=len(M)
    while n:
        if any(M[i][i]<0 for i in range(n)): return False
        k=next((i for i in range(n) if M[i][i]>0),None)
        if k is None: return all(x==0 for r in M for x in r)
        for i in range(n):
            if M[i][i]==0 and any(M[i]): return False
        p=M[k][k]; idx=[i for i in range(n) if i!=k]
        M=[[M[i][j]-M[i][k]*M[k][j]/p for j in idx] for i in idx]; n-=1
    return True
def gram(C,t):
    a=len(C);b=len(C[0]); N=a+b; G=[[t]*N for _ in range(N)]
    for i in range(N): G[i][i]+=2
    for i in range(a):
        for j in range(b): G[i][a+j]-=C[i][j]; G[a+j][i]-=C[i][j]
    return G
def solve(C):
    # integer solutions of 2m+2=C m', 2m'+2=C^T m ; returns (solution, nullity)
    a=len(C);b=len(C[0]);N=a+b
    A=[[F(0)]*(N+1) for _ in range(N)]
    for i in range(a):
        A[i][i]=F(2);A[i][N]=F(-2)
        for j in range(b): A[i][a+j]=F(-C[i][j]); A[a+j][i]=F(-C[i][j])
    for j in range(b): A[a+j][a+j]=F(2);A[a+j][N]=F(-2)
    r=0;pv=[]
    for c in range(N):
        k=next((i for i in range(r,N) if A[i][c]),None)
        if k is None: continue
        A[r],A[k]=A[k],A[r];p=A[r][c];A[r]=[x/p for x in A[r]]
        for i in range(N):
            if i!=r and A[i][c]: f=A[i][c];A[i]=[x-f*y for x,y in zip(A[i],A[r])]
        r+=1;pv.append(c)
    if any(A[i][N] for i in range(r,N)): return None
    return [A[i][N] for i in range(r)],N-r,pv,A
def cands(t,maxb):
    """all C up to row order (rows nondecreasing), column order normalised by sorting"""
    out=[]
    for b in range(1,maxb+1):
        rows=[r for r in product((1,-1),repeat=b)]
        # columns sorted canonical: keep set of canonical matrices level by level
        lvl={()}
        while lvl:
            nx=set()
            for C in lvl:
                for r in rows:
                    D=C+(r,)
                    cols=sorted(zip(*D)); D2=tuple(sorted(zip(*cols)))
                    cols=sorted(zip(*D2)); D2=tuple(sorted(zip(*cols)))
                    if D2 in nx: continue
                    if len(D2)<=b and psd(gram(D2,t)): nx.add(D2)
            out+=nx; lvl=nx
    return out
import sys
for v,mb in ((4,8),(5,7),(6,6),(7,5),(8,5),(9,5),(10,5),(11,5)):
    if len(sys.argv)>1 and str(v) not in sys.argv[1:]: continue
    cs=cands(F(1,2*v),mb); good=[]; fam=0
    for C in cs:
        z=solve(C)
        if z is None: continue
        if z[1]: fam+=1; good.append(("family",z[1],C)); continue
        if all(x>0 and x.denominator==1 for x in z[0]) and sum(z[0])==4*v: good.append((list(map(int,z[0])),C))
    print("v",v,"matrices",len(cs),"left",len(good),"families",fam,round(time.time()-t0,1),flush=True)
    for g in good[:12]: print("   ",g)
