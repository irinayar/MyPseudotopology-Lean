"""Exact test of the steps of the bound r >= n+8 (n = 2 mod 4, n >= 10) on known boundary laws. N(i,j) = number of used classes with equal bits at i,j."""
import sys,os,json,collections; sys.path.insert(0,os.path.dirname(os.path.abspath(sys.argv[0])))
from fractions import Fraction as F
from itertools import combinations
import oddpairs as O
def classes(law):
    d={}
    for x,p in law: x=tuple(map(int,x)); x=x if x[0]==1 else tuple(-t for t in x); d[x]=d.get(x,0)+F(p)
    return d
def test(name,L,n):
    r=len(L); M=F(n-2,(n-1)*(n+2)); assert sum(L.values())==1 and all(sum(x)==0 and 0<p<=M for x,p in L.items()); X=list(L.items()); h=collections.Counter(); tot=0; near=0
    for i,j in combinations(range(n),2):
        A=[(tuple(t*x[i] for t in x),p) for x,p in X if x[i]==x[j]]; N=len(A); h[N]+=1; tot+=N
        assert sum(p for x,p in A)==F(n-2,2*(n-1)); S=[sum(x[k] for x,p in A) for k in range(n) if k not in(i,j)]; assert sum(S)==-2*N
        s=sum(M-p for x,p in A); assert s==(N-F(n+2,2))*M
        for k,q in zip([k for k in range(n) if k not in(i,j)],S):
            assert sum(p*x[k] for x,p in A)==F(-1,n-1); assert (q-N)%2==0 and abs(M*q+F(1,n-1))<=s
        if N==(n+6)//2: near+=1; assert set(S)<={-2,0} or n<10
    assert tot==r*n*(n-2)//4
    ok=min(h)>=(n+6)/2 and r>=n+8; print(f"{name:12s} n={n:2d} classes {r:3d} n+8={n+8:3d}  N(i,j): {dict(sorted(h.items()))}  least allowed {(n+6)//2}  {'ok' if ok else 'bound fails'}",flush=True); return ok
for m in (3,5,7,9,11,13,17,19): law,_=O.odd(m); test("odd m=%d"%m,classes(law),2*m)
R=json.load(open("run1_found14.json")); sm=0
for q in R:
    L={}
    for ms,w in q[6]:
        f=F(w).limit_denominator(3000)
        for m in ms: x=tuple(1 if m>>i&1 else -1 for i in range(14)); x=x if x[0]==1 else tuple(-t for t in x); L[x]=L.get(x,0)+f
    if sum(L.values())==1: sm+=test("found",L,14)
print("laws from the search:",sm)
for n in range(10,2000,4): assert (n-1)*(n+6)>(n-2)*(n+7) and F(n+2,n-2).denominator>1 and (n+4)//2%2==1 and -2-F(4,n-2)>-3
print("arithmetic of the proof checked for n = 10, 14, ..., 1998")
