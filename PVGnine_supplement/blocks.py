"""All block structures on 18 sites for 28 classes in which no three blocks are joined pairwise.

Part B has 9-d sites, part A has 9+d sites, each part is split into blocks.  Two blocks are joined or not.
For a block of size s in a part with m sites: (sizes joined in the same part) - (sizes joined in the other part) = s + m/2 - 3.
4Q restricted to vectors that are constant on blocks must be positive semidefinite.  A partial structure is dropped
only if an integer vector with a negative value is found, so rounding errors cannot lose a structure.
Usage: python blocks.py structures_18.json      (compares with the list of the first program)
"""
import sys,json,collections,time
import numpy as np
from multiprocessing import Pool
def partitions(n,m):
    if n==0: yield (); return
    for a in range(min(n,m),0,-1):
        for r in partitions(n-a,a): yield (a,)+r
def negative(Q):
    "True only if an integer vector v with v^T Q v < 0 is found"
    w,V=np.linalg.eigh(Q.astype(float))
    if w[0]>-1e-6: return False
    v=np.rint(V[:,0]*10**5).astype(np.int64); return int(v@Q@v)<0
def search(d,b,a):
    "blocks b in B and a in A; the blocks are treated one after the other, each time all its joins to later blocks are chosen"
    s=b+a; n=len(s); side=[0]*len(b)+[1]*len(a); need=[x+((9-d) if t==0 else (9+d))//2-3 for x,t in zip(s,side)]
    sg=[[1 if side[i]==side[j] else -1 for j in range(n)] for i in range(n)]; N=[0]*n; out=[]; Q=np.zeros((n,n),np.int64)
    for i in range(n):
        for j in range(n): Q[i,j]=21*s[i]**2+6*s[i] if i==j else s[i]*s[j]*(5 if side[i]==side[j] else 3)
    # the largest blocks first
    order=sorted(range(n),key=lambda i:-s[i]); s=[s[i] for i in order]; side=[side[i] for i in order]; need=[need[i] for i in order]; Q=Q[np.ix_(order,order)]; sg=[[1 if side[i]==side[j] else -1 for j in range(n)] for i in range(n)]
    def bounds(k,start):
        lo=hi=0
        for j in range(start,n):
            if j!=k and not N[k]&N[j]:
                if sg[k][j]>0: hi+=s[j]
                else: lo-=s[j]
        return lo,hi
    def row(i,rem):
        if i==n: out.append((tuple(s),tuple(side),tuple(N))); return
        for k in range(i,n):
            lo,hi=bounds(k,i)
            if not lo<=rem[k]<=hi: return
        # the entries between the first i blocks and block k are known
        if i:
            for k in range(i,n):
                ix=list(range(i))+[k]
                if negative(Q[np.ix_(ix,ix)]): return
        def pick(j,r,rem):
            if j==n:
                if r==0: row(i+1,rem)
                return
            lo=hi=0
            for k in range(j,n):
                if not N[i]&N[k]:
                    if sg[i][k]>0: hi+=s[k]
                    else: lo-=s[k]
            if not lo<=r<=hi: return
            pick(j+1,r,rem)
            if N[i]&N[j]: return                                   # a common neighbour would give three joined blocks
            if j>i+1 and s[j]==s[j-1] and side[j]==side[j-1] and N[j]==N[j-1]: return    # equal blocks with equal joins so far: the earlier one is joined first
            N[i]|=1<<j; N[j]|=1<<i; Q[i,j]-=16*s[i]*s[j]; Q[j,i]=Q[i,j]; r2=list(rem); r2[j]-=sg[i][j]*s[i]
            pick(j+1,r-sg[i][j]*s[j],r2)
            N[i]^=1<<j; N[j]^=1<<i; Q[i,j]+=16*s[i]*s[j]; Q[j,i]=Q[i,j]
        pick(i+1,rem[i],rem)
    row(0,need); return [(d,)+o for o in out if not negative_full(o)]
def negative_full(o):
    s,side,N=o; n=len(s)
    return negative(np.array([[21*s[i]**2+6*s[i] if i==j else s[i]*s[j]*((5 if side[i]==side[j] else 3)-16*(N[i]>>j&1)) for j in range(n)] for i in range(n)],dtype=np.int64))
def canon(o):
    "isomorphism invariant refinement, then the smallest matrix over the remaining orders"
    d,s,side,N=o; n=len(s); adj=[[N[i]>>j&1 for j in range(n)] for i in range(n)]; best=[None]
    def refine(c):
        while True:
            k=[(c[i],tuple(sorted((c[j],adj[i][j]) for j in range(n) if j!=i))) for i in range(n)]; l=sorted(set(k)); e=[l.index(x) for x in k]
            if len(set(e))==len(set(c)): return e
            c=e
    def go(c):
        c=refine(c); cl=collections.Counter(c); m=[x for x in sorted(cl) if cl[x]>1]
        if not m:
            p=sorted(range(n),key=lambda i:c[i]); t=(tuple((side[i],s[i]) for i in p),tuple(tuple(adj[i][j] for j in p) for i in p))
            if best[0] is None or t<best[0]: best[0]=t
            return
        T=[i for i in range(n) if c[i]==m[0]]
        for i in (T if not twins(T) else T[:1]): go([2*x+(x==m[0] and j!=i) for j,x in enumerate(c)])
    def twins(T): return all(all(adj[T[0]][k]==adj[i][k] for k in range(n) if k not in (i,T[0])) for i in T)
    l=sorted(set(zip(side,s))); go([l.index((side[i],s[i])) for i in range(n)]); return (d,)+best[0]
def job(a): return [canon(o) for o in search(*a)]
def main(F,workers=4):
    A=json.load(open(F)); ref=collections.defaultdict(set); T0=time.time()
    for d,p,z,E,*_ in A:
        n=len(p); side=[1 if x=='A' else 0 for x in p]; N=[0]*n
        for i,j in E: N[i]|=1<<j; N[j]|=1<<i
        if any(N[i]&N[j] for i,j in E): continue
        ref[d].add(canon((d,tuple(z),tuple(side),tuple(N))))
    with Pool(workers) as P:
        for d in DS:
            L=[(d,b,a) for b in (partitions(9-d,9) if d<9 else [()]) for a in partitions(9+d,18)]; got=set(); leaves=0
            for r in P.imap_unordered(job,L,chunksize=1): leaves+=len(r); got|=set(r)
            print('d =',d,'structures',len(got),'found',leaves,'times; in the list',len(ref[d]),'equal' if got==ref[d] else 'DIFFERENT',round(time.time()-T0),'s',flush=True)
if __name__=="__main__": DS=[int(x) for x in sys.argv[2].split(",")]; main(sys.argv[1])
