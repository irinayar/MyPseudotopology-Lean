# exact check, written independently of lp30.py: full 30x30 matrices, one representative per orbit of patterns
import sys,json,itertools
from fractions import Fraction as F
from math import comb,lcm
from collections import Counter
def inv(A):
    n=len(A);A=[r[:]+[F(int(i==j)) for j in range(n)] for i,r in enumerate(A)]
    for i in range(n):
        p=next(r for r in range(i,n) if A[r][i]!=0);A[i],A[p]=A[p],A[i];d=A[i][i];A[i]=[x/d for x in A[i]]
        for r in range(n):
            if r!=i and A[r][i]!=0: g=A[r][i];A[r]=[x-g*y for x,y in zip(A[r],A[i])]
    return [r[n:] for r in A]
def check(i):
    d=json.load(open(f"c30_{i}.json"));f=d["f"]
    site=[(b,s) for b in range(5) for s in [0]*f[b]+[1]*(6-f[b])]; n=30
    assert len(site)==30 and sum(f)==15
    c=[1-2*s for b,s in site]; U=[[int(x!=y and site[x][0]==site[y][0]) for y in range(n)] for x in range(n)]
    e=F(4,n-2);kap=6-2*e
    C=[[(n+10)*(x==y)-2+c[x]*c[y]+4*U[x][y] for y in range(n)] for x in range(n)]
    Q=[[kap*(x==y)-(1-e)+c[x]*c[y]+4*U[x][y] for y in range(n)] for x in range(n)]
    assert all(sum(r)==0 for r in C) and all(sum(r)==0 for r in Q) and C[0][0]==39 and Q[0][0]==F(41,7)
    R=inv([[Q[x][y]+1 for y in range(n)] for x in range(n)]); den=lcm(*[v.denominator for r in R for v in r])
    pt=[2*b+s for b,s in site]; P=sorted(set(pt)); rep={p:pt.index(p) for p in P}; sz=Counter(pt)
    # R is constant on pairs of parts, apart from the diagonal
    off={(p,q):[R[x][y] for x in range(n) for y in range(n) if x!=y and pt[x]==p and pt[y]==q] for p in P for q in P}
    assert all(len(set(v))<=1 for v in off.values())
    dg={p:{R[x][x] for x in range(n) if pt[x]==p} for p in P}; assert all(len(v)==1 for v in dg.values())
    Rp={k:(int(v[0]*den) if v else 0) for k,v in off.items()}; Dg={p:int(min(v)*den) for p,v in dg.items()}
    Y,Z=d["Y"],d["Z"]
    assert all(Y[u][v]==Y[v][u] and Z[u][v]==Z[v][u] for u in range(10) for v in range(10))
    # invariance under exchanging equal blocks
    for a in range(5):
        for b in range(a):
            if f[a]==f[b]:
                pr=list(range(10)); pr[2*a],pr[2*b],pr[2*a+1],pr[2*b+1]=2*b,2*a,2*b+1,2*a+1
                assert all(M[pr[u]][pr[v]]==M[u][v] for M in(Y,Z) for u in P for v in P)
    total=39*d["y0"]+F(41,7)*d["z0"]+sum(Y[pt[x]][pt[y]]*C[x][y]+Z[pt[x]][pt[y]]*Q[x][y] for x in range(n) for y in range(n))
    base=sum(sz[p]*(Dg[p]-Rp[p,p]) for p in P)
    big=F(0);smallsum=F(0);cnt=0;orb=0
    groups={}
    for b in range(5): groups.setdefault(f[b],[]).append(b)
    gl=list(groups.items())
    per=[list(itertools.combinations_with_replacement([(f0-2*i,6-f0-2*j,comb(f0,i)*comb(6-f0,j)) for i in range(f0+1) for j in range(7-f0)],len(bs))) for f0,bs in gl]
    for ch in itertools.product(*per):
        if sum(o[0]+o[1] for g in ch for o in g): continue
        z=[0]*10; mult=1
        for (f0,bs),g in zip(gl,ch):
            for b,o in zip(bs,g): z[2*b],z[2*b+1]=o[0],o[1]; mult*=o[2]
            left=len(bs)
            for v in Counter(g).values(): mult*=comb(left,v); left-=v
        cnt+=mult; orb+=1
        zp=[(p,z[p]) for p in P if z[p]]
        h=base+sum(Rp[p,q]*a*b for p,a in zp for q,b in zp)       # den * x^T (Q+J)^-1 x
        vy=d["y0"]+sum(Y[p][q]*a*b for p,a in zp for q,b in zp); vz=d["z0"]+sum(Z[p][q]*a*b for p,a in zp for q,b in zp)
        val=vy+(vz*F(den,max(h,den)) if vz>0 else 0)
        if val>0:
            if mult<39: smallsum+=val*mult
            elif val>big: big=val
    assert cnt==comb(30,15)
    margin=total-39*big-smallsum
    print(i,f,"orbits",orb,"margin/|max|",round(float(margin)/max(abs(v) for r in Y+Z for v in r),4),"OK" if margin>0 else "FAIL",flush=True)
for a in sys.argv[1:]: check(int(a))
