"""Possible matrices C of a boundary law with 29 classes on 18 sites.
Part A has 9+d sites, part B has 9-d sites, d even.  C = 29 on the diagonal, 1+4s inside a part, -1+4s between the parts, s in {-1,0,1}.
s=1 inside a part means: same block (equal rows).  Conditions used: row sums 0, the conditions for three sites, 4C-90I+5J positive semidefinite.
Rows are fixed one after the other; for the pairs of later blocks only the values are kept that the known rows allow (Schur complement, tolerance 1e-6).
Usage: python list29.py d seconds workers"""
import os,sys; os.environ["OPENBLAS_NUM_THREADS"]="1"
import numpy as np, time, collections
from multiprocessing import Pool
def partitions(n,m):
    if n==0: yield (); return
    for a in range(min(n,m),0,-1):
        for r in partitions(n-a,a): yield (a,)+r
def okabc(same_ij,same_ik,same_jk,x,y,z):
    "x=s_ij, y=s_ik, z=s_jk"
    a,b,c=[(1 if t else -1)+4*v for t,v in ((same_ij,x),(same_ik,y),(same_jk,z))]
    return a+b+c>=-9 and a-b-c>=-5 and b-a-c>=-5 and c-a-b>=-5
TAB={(p,q,r):frozenset((x,y,z) for x in (-1,0,1) for y in (-1,0,1) for z in (-1,0,1) if okabc(p,q,r,x,y,z)) for p in (0,1) for q in (0,1) for r in (0,1)}
class Out(Exception): pass
def search(d,b,a,limit):
    s=list(b)+list(a); side=[0]*len(b)+[1]*len(a); n=len(s); o=sorted(range(n),key=lambda i:(-s[i],side[i])); s=[s[i] for i in o]; side=[side[i] for i in o]
    need=[(-7-d//2 if side[i] else -7+d//2)-(s[i]-1) for i in range(n)]
    same=[[int(side[i]==side[j]) for j in range(n)] for i in range(n)]; rt=np.sqrt(np.array(s,float)); base=np.array([[9. if same[i][j] else 1. for j in range(n)] for i in range(n)])*np.outer(rt,rt); step=16*np.outer(rt,rt)
    dia=np.array([31+25*(x-1.) for x in s]); X=[[0]*n for _ in range(n)]; out=[]; t0=time.time(); nodes=[0]
    dom0=[[None if i==j else ((-1,0) if same[i][j] else (-1,0,1)) for j in range(n)] for i in range(n)]
    def row(i,dom,rem):
        nodes[0]+=1
        if time.time()-t0>limit: raise Out
        if i:
            K=np.array([[dia[p] if p==q else base[p,q]+step[p,q]*X[p][q] for q in range(n)] for p in range(i)]); A=K[:,:i]; B=K[:,i:]
            w,V=np.linalg.eigh(A)
            if w[0]<-1e-6: return
            g=w>1e-7; Y=V.T@B
            if (np.abs(Y[~g])>1e-2).any(): return
            Y=Y[g]/np.sqrt(w[g])[:,None]; G=Y.T@Y; r=dia[i:]-np.diag(G)
            if r.size and r.min()<-1e-6: return
            if i==n: out.append((d,tuple(s),tuple(side),tuple(map(tuple,X)))); return
            e=np.sqrt(np.maximum(r,0)); E=np.outer(e,e)+1e-4; dom=[list(x) for x in dom]
            for p in range(i,n):
                for q in range(p+1,n):
                    v=tuple(x for x in dom[p][q] if abs(base[p,q]+step[p,q]*x-G[p-i,q-i])<=E[p-i,q-i])
                    if not v: return
                    dom[p][q]=dom[q][p]=v
        for k in range(i,n):
            lo=sum(s[j]*dom[k][j][0] for j in range(i,n) if j!=k); hi=sum(s[j]*dom[k][j][-1] for j in range(i,n) if j!=k)
            if not lo<=rem[k]<=hi: return
        if i==n-1:
            if rem[i]==0: row(n,dom,rem)
            return
        suf=[(0,0)]*(n+1)
        for j in range(n-1,i,-1): suf[j]=(suf[j+1][0]+s[j]*dom[i][j][0],suf[j+1][1]+s[j]*dom[i][j][-1])
        def pick(j,r,rem):
            if not suf[j][0]<=r<=suf[j][1]: return
            if j==n: row(i+1,dom,rem); return
            for v in dom[i][j]:
                if j>i+1 and s[j]==s[j-1] and side[j]==side[j-1] and v>X[i][j-1] and all(X[h][j]==X[h][j-1] for h in range(i)): continue
                if any((X[h][i],X[h][j],v) not in TAB[same[h][i],same[h][j],same[i][j]] for h in range(i)): continue
                X[i][j]=X[j][i]=v; r2=list(rem); r2[j]-=s[i]*v; pick(j+1,r-s[j]*v,r2)
            X[i][j]=X[j][i]=0
        pick(i+1,rem[i],rem)
    try: row(0,dom0,need); fin=True
    except Out: fin=False
    return b,a,fin,nodes[0],round(time.time()-t0,1),out
def canon(o):
    d,s,side,X=o; n=len(s); best=[None]
    def refine(c):
        while True:
            k=[(c[i],tuple(sorted((c[j],X[i][j]) for j in range(n) if j!=i))) for i in range(n)]; l=sorted(set(k)); e=[l.index(x) for x in k]
            if len(set(e))==len(set(c)): return e
            c=e
    def go(c):
        c=refine(c); cl=collections.Counter(c); m=[x for x in sorted(cl) if cl[x]>1]
        if not m:
            p=sorted(range(n),key=lambda i:c[i]); t=(tuple((side[i],s[i]) for i in p),tuple(tuple(X[i][j] for j in p) for i in p))
            if best[0] is None or t<best[0]: best[0]=t
            return
        for i in [i for i in range(n) if c[i]==m[0]]: go([2*x+(x==m[0] and j!=i) for j,x in enumerate(c)])
    l=sorted(set(zip(side,s))); go([l.index((side[i],s[i])) for i in range(n)]); return (d,)+best[0]
def job(a): return search(*a)
if __name__=="__main__":
    d,lim,wk=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); L=[(d,b,a,lim) for b in partitions(9-d,9) for a in partitions(9+d,18)]; got=set(); un=[]; t=time.time(); nd=0
    with Pool(wk) as p:
        for b,a,f,k,sec,out in p.imap_unordered(job,L,chunksize=1):
            nd+=k; got|={canon(o) for o in out[:3000]}
            if not f: un.append((b,a,len(out)))
    import json; json.dump({'structures':sorted(got),'unfinished':un},open(f'matrices29_d{d}.json','w'))
    print('d',d,'cases',len(L),'nodes',nd,'structures',len(got),'unfinished',len(un),un[:8],round(time.time()-t),'s',flush=True)
