# usage: sizes_exact.py n0 .  Positive integer solutions of 2s_i+sum s_ij t_j=-3, 2t_j+sum s_ij s_i=-3 for every matrix of lists_n0.json with n=sum>=n0, n=2 mod 4 (exact)
# then: is Q>=0? rejected by an integer vector on the blocks
import sys,json,itertools,time
from fractions import Fraction as F
from collections import Counter
import numpy as np
n0=int(sys.argv[1]); L=json.load(open(f"lists_{n0}.json")); t0=time.time()
def rref(A):
    A=[r[:] for r in A]; piv=[]; r=0
    for c in range(len(A[0])-1):
        k=next((i for i in range(r,len(A)) if A[i][c]!=0),None)
        if k is None: continue
        A[r],A[k]=A[k],A[r]; x=A[r][c]; A[r]=[y/x for y in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]!=0: g=A[i][c]; A[i]=[y-g*z for y,z in zip(A[i],A[r])]
        piv.append(c); r+=1
    return A[:r],piv,any(A[i][-1]!=0 for i in range(r,len(A)))
good={}; bad=Counter(); stat=Counter(); badl=[]
for key,mats in L.items():
    p,q=map(int,key.split(",")); m=p+q
    for cd in mats:
        s=[[1-2*((c>>i)&1) for c in cd] for i in range(p)]
        M=[[2*(i==j) for j in range(m)] for i in range(m)]
        for i in range(p):
            for j in range(q): M[i][p+j]=M[p+j][i]=s[i][j]
        R,piv,inc=rref([[F(v) for v in r]+[F(-3)] for r in M])
        if inc: stat["no real solution"]+=1; continue
        free=[c for c in range(m) if c not in piv]
        n=sum(r[-1] for r in R)            # the kernel is orthogonal to 1, so n does not depend on the free variables
        assert all(1-sum(r[c] for r in R)==0 for c in free)
        if n.denominator!=1 or n<n0 or n%4!=2: stat["n not integral, too small or not 2 mod 4"]+=1; continue
        n=int(n); stat["free %d"%len(free)]+=1
        # enumerate free variables one by one; 1<=z<=n; prune with the remaining range by simple interval bounds
        sols=[]
        def rec(k,val):
            lo=[]
            for r in R:
                b=r[-1]-sum(r[c]*v for c,v in zip(free,val)); hi=b
                for c in free[k:]: hi+= -r[c]*1 if r[c]>0 else -r[c]*n
                if hi<1: return
                if k==len(free):
                    if b.denominator!=1: return
                    lo.append(int(b))
            if k==len(free):
                z=[0]*m
                for c,v in zip(piv,lo): z[c]=v
                for c,v in zip(free,val): z[c]=v
                sols.append(z); return
            for v in range(1,n+1-sum(val)): rec(k+1,val+[v])
        rec(0,[])
        for z in sols:
            assert all(sum(a*b for a,b in zip(r,z))==-3 for r in M) and sum(z)==n
            # normal form of the structure (sizes and neighbour sizes) for counting
            nb=lambda i:tuple(sorted(z[j] for j in range(m) if M[i][j]==1))
            a=tuple(sorted((z[i],nb(i)) for i in range(p))); b=tuple(sorted((z[i],nb(i)) for i in range(p,m))); nf=(a,b)
            # (n-2)*v^TQv for v constant x_i on block i: Q=(2-2e)I+eJ+2(lifted M), e=4/(n-2)
            Z=np.array(z,float); e=4/(n-2); W=(2-2*e)*np.diag(1/Z)+e+2*np.array(M,float); w,V=np.linalg.eigh(np.sqrt(np.outer(Z,Z))*W); v=V[:,0]/np.sqrt(Z)
            r=False
            for sc in (10,1000,10**5):
                x=[int(round(t*sc/abs(v).max())) for t in v]
                val=(2*n-12)*sum(zi*xi*xi for zi,xi in zip(z,x))+4*sum(zi*xi for zi,xi in zip(z,x))**2+2*(n-2)*sum(M[i][j]*z[i]*x[i]*z[j]*x[j] for i in range(m) for j in range(m))
                if val<0: r=True; break
            if r:
                bad[n]+=1
                if n>=46: badl.append((n,p,q,z,cd,x,val))
            else: good.setdefault(n,set()).add(min((a,b),(b,a)))
print(dict(stat)); print("excluded by an integer vector:",dict(bad)); print("left:",{n:len(g) for n,g in good.items()},round(time.time()-t0,1),"s")
for x in badl: print(x)
for n,g in good.items():
    if n>=46: print(n,g)
json.dump({n:sorted(map(str,g)) for n,g in good.items()},open(f"left_{n0}.json","w"),indent=0)
