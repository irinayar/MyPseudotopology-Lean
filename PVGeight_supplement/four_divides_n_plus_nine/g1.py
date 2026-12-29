# n=4v sites, n+8 patterns.  Blocks of sites; graph: joined = (distance 4 inside a part) or (distance 1 between the parts).
# condition 4v(I-Adj)+v J+c c^T >= 0 (exact).  Step 1: connected graphs inside part A.
from fractions import Fraction as F
import time,sys
def psd(M):
    M=[r[:] for r in M]; n=len(M)
    while n:
        if any(M[i][i]<0 for i in range(n)): return False
        k=next((i for i in range(n) if M[i][i]>0),None)
        if k is None: return all(x==0 for r in M for x in r)
        for i in range(n):
            if M[i][i]==0 and any(M[i]): return False
        p=M[k][k]; idx=[i for i in range(n) if i!=k]
        M=[[F(M[i][j]*p-M[i][k]*M[k][j]) for j in idx] for i in idx]; n-=1
        # rescale rows symmetric is not needed; divide by positive p to keep numbers small
        M=[[x/p for x in r] for r in M]
    return True
def mat(adj,c,v):
    n=len(adj); return [[(4*v if i==j else 0)-(4*v if adj[i]>>j&1 else 0)+v+c[i]*c[j] for j in range(n)] for i in range(n)]
def canon(adj,c):
    n=len(adj)
    def refine(col):
        while True:
            key=[(col[i],tuple(sorted(col[j] for j in range(n) if adj[i]>>j&1))) for i in range(n)]
            o={k:r for r,k in enumerate(sorted(set(key)))}; new=[o[k] for k in key]
            if len(o)==len(set(col)): return new
            col=new
    best=None
    def rec(col):
        nonlocal best
        col=refine(col); cl={}
        for i,x in enumerate(col): cl.setdefault(x,[]).append(i)
        big=[x for x in sorted(cl) if len(cl[x])>1]
        if not big:
            p=sorted(range(n),key=lambda i:col[i]); pos={q:i for i,q in enumerate(p)}
            z=(tuple(c[q] for q in p),tuple(sum(1<<pos[j] for j in range(n) if adj[q]>>j&1) for q in p))
            if best is None or z<best: best=z
            return
        x=min(big,key=lambda y:len(cl[y])); seen=[]
        for i in cl[x]:
            # twins (same neighbours) give the same branch
            if any((adj[i]&~(1<<j))==(adj[j]&~(1<<i)) for j in seen): continue
            seen.append(i); rec([2*y+(1 if k!=i and y==x else 0) for k,y in enumerate(col)])
    rec([0 if x>0 else 1 for x in c]); return best
def tri_free_sets(adj):
    n=len(adj); out=[0]
    for i in range(n): out+=[s|1<<i for s in out if not adj[i]&s]
    return out
if __name__=="__main__":
    v=4; t0=time.time(); lvl={canon([0],[1])}; k=1; allA=[]
    while lvl:
        allA+=lvl; print(k,len(lvl),round(time.time()-t0,1),flush=True); nx=set(); bad=0
        for c,adj in lvl:
            for s in tri_free_sets(adj):
                if not s: continue
                a=[x|((1<<k) if s>>i&1 else 0) for i,x in enumerate(adj)]+[s]; cc=[1]*(k+1)
                z=canon(a,cc)
                if z in nx: continue
                if psd(mat(a,cc,v)): nx.add(z)
        lvl=nx; k+=1
        if time.time()-t0>45: print("stopped"); break
    open("A.txt","w").write(repr(allA))
