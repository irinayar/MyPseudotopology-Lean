# All boundary laws with 14 patterns on 8 sites and with 18 patterns on 10 sites, up to permutations of the sites.
# Uses these facts proved in the article: any two sites agree in exactly 6 of the 14 patterns (8 of the 18 classes),
# and every pattern (class) has exactly one partner, with product 4 or -8 (6 or -6).  Integer arithmetic only.
import itertools,time
import numpy as np
from collections import Counter
t0=time.time()
def subsets(n): return [sum(1<<i for i in c) for c in itertools.combinations(range(n),n//2)]
def isos(A,B,n,count=False):
    """permutations of the sites that take the set A of patterns to B"""
    a=[tuple(x>>i&1 for x in A) for i in range(n)]; b=[tuple(x>>i&1 for x in B) for i in range(n)]
    k=len(A); tot=0
    def rec(i,pa,pb,used):
        nonlocal tot
        if i==n: tot+=1; return not count
        qa=[2*u+v for u,v in zip(pa,a[i])]; ca=Counter(qa)
        for j in range(n):
            if not used>>j&1:
                qb=[2*u+v for u,v in zip(pb,b[j])]
                if Counter(qb)==ca and rec(i+1,qa,qb,used|1<<j): return True
        return False
    rec(0,[1]*k,[1]*k,0); return tot
def inv(A,n):
    k=len(A); bl=Counter(tuple(sorted(Counter((x&y).bit_count() for y in A).items())) for x in A)
    tr=Counter(sum((x&t)==t for x in A) for t in (1<<i|1<<j|1<<l for i,j,l in itertools.combinations(range(n),3)))
    qd=Counter(sum((x&t)==t for x in A) for t in (sum(1<<i for i in c) for c in itertools.combinations(range(n),4)))
    return (tuple(sorted(bl.items())),tuple(sorted(tr.items())),tuple(sorted(qd.items())))
def classes(sets,n):
    reps={}
    for A in sets:
        k=inv(A,n)
        for B in reps.setdefault(k,[]):
            if isos(A,B,n): break
        else: reps[k].append(A)
    return [A for v in reps.values() for A in v]
def solve(n,X,start,size,total,near):
    """All sets of `size` elements of the list X that contain `start`, such that any two sites agree in
    exactly `total` elements and every element x has exactly one partner y in the set, near(x,y).
    Sets of elements are kept as bit masks."""
    prs=list(itertools.combinations(range(n),2)); ix={x:k for k,x in enumerate(X)}
    AG=[sum(1<<k for k,x in enumerate(X) if (x>>i&1)==(x>>j&1)) for i,j in prs]
    NB=[sum(1<<k for k,y in enumerate(X) if y!=x and near(x,y)) for x in X]
    out=[];nodes=0
    def bits(m):
        while m: b=m&-m; yield b.bit_length()-1; m^=b
    def rec(c,ch,cm,single,need):
        # c: candidates, cm: mask of the chosen ones, single: chosen element without a partner (or None)
        nonlocal nodes; nodes+=1
        best=None
        for a in AG:
            l=total-(cm&a).bit_count()
            if l<0: return
            k=(c&a).bit_count()
            if l==0:
                c&=~a; k=0
            elif k==l: pass
            if k<l: return
            if l and (best is None or k-l<best[0]): best=(k-l,a)
        for a in AG:
            if (c&~a).bit_count()<need-(total-(cm&a).bit_count()): return
        if need==0: out.append(tuple(X[k] for k in ch)); return
        br=c&NB[single] if single is not None else c&best[1]
        for k in bits(br):
            c&=~(1<<k)
            if single is None: rec(c,ch+[k],cm|1<<k,k,need-1)
            else: rec(c&~NB[single]&~NB[k],ch+[k],cm|1<<k,None,need-1)
    a,b=(ix[s] for s in start); full=(1<<len(X))-1
    rec(full&~(1<<a|1<<b)&~NB[a]&~NB[b],[a,b],1<<a|1<<b,None,size-2)
    return out,nodes
def report(name,sets,n):
    f=classes(sets,n); print(name,len(sets),"sets; up to permutations of the sites:",len(f),"; symmetries:",sorted(isos(A,A,n,True) for A in f),"; seconds",round(time.time()-t0),flush=True); return f
# ---- 8 sites, every pattern has a neighbour (product 4 or -8): 14 patterns, 6 agreements
X=subsets(8); d8=lambda x,y:8-2*(x^y).bit_count(); nb8=lambda x,y:d8(x,y) in (4,-8); x0=15
al=[]
for x1 in (0b10111,0b11110000):
    o,nd=solve(8,X,[x0,x1],14,6,nb8); print("8 sites, product of the first two",d8(x0,x1),":",len(o),"sets",nd,"nodes",flush=True); al+=o
print("  sums of the columns:",Counter(tuple(sorted(sum(x>>i&1 for x in A) for i in range(8))) for A in al))
e8=report("8 sites:",[A for A in al if all(sum(x>>i&1 for x in A)==7 for i in range(8))],8)
# check by counting pairs (set, pair of partners in it) in two ways; 560 pairs of patterns have the product 4 and 35 the product -8
from math import factorial
n4,n8=(sum(1 for x,y in itertools.combinations(X,2) if d8(x,y)==z) for z in (4,-8))
lab=sum(factorial(8)//isos(A,A,8,True) for A in e8); k4=sum(x1_ in A for A in al for x1_ in (0b10111,)); k8=len(al)-k4
print("8 sites, check:",lab,"sets in all; 7 *",lab,"=",7*lab,"=",n4,"*",k4,"+",n8,"*",k8,"=",n4*k4+n8*k8); assert 7*lab==n4*k4+n8*k8
# ---- 10 sites: 18 classes, represented by the pattern with the sign + at site 0, 8 agreements
X=[x for x in subsets(10) if x&1]; nb10=lambda x,y:abs(10-2*(x^y).bit_count())==6
o,nd=solve(10,X,[0b11111,0b101111],18,8,nb10); print("10 sites:",nd,"nodes",flush=True)
print("10 sites: sets of 18 classes with the two given ones:",len(o),flush=True)
def orbits(sets,gens,act):
    """One set from each orbit of the group generated by gens. The list `sets` must be invariant."""
    todo=set(frozenset(A) for A in sets); reps=[]
    while todo:
        A=min(todo,key=sorted); todo.discard(A); st=[A]; reps.append(tuple(sorted(A)))
        while st:
            B=st.pop()
            for g in gens:
                C=frozenset(act(g,x) for x in B)
                if C in todo: todo.discard(C); st.append(C)
    return reps
def move(g,x): return sum(1<<g[i] for i in range(10) if x>>i&1)
def movec(g,x):
    y=move(g,x); return y if y&1 else 1023^y
def tr(*c):
    g=list(range(10))
    for i,j in c: g[i],g[j]=g[j],g[i]
    return g
# permutations of the sites that preserve the two given classes together
gens=[tr((0,1)),tr((1,2)),tr((2,3)),tr((6,7)),tr((7,8)),tr((8,9)),tr((4,5)),tr((0,6),(1,7),(2,8),(3,9))]
two={0b11111,0b101111}; assert all({movec(g,x) for x in two}==two for g in gens)
S0=set(frozenset(A) for A in o); assert all(frozenset(movec(g,x) for x in A) in S0 for A in S0 for g in gens)
o2=orbits(o,gens,movec); print("orbits of the permutations that preserve the two given classes:",len(o2),round(time.time()-t0),"s",flush=True)
full=lambda A:tuple(A)+tuple(1023^x for x in A)
c10=classes([full(A) for A in o2],10)
print("up to permutations:",len(c10),"symmetries",sorted(isos(A,A,10,True) for A in c10),round(time.time()-t0),"s",flush=True)
np6=sum(1 for x,y in itertools.combinations(X,2) if nb10(x,y)); lab=sum(factorial(10)//isos(A,A,10,True) for A in c10)
print("10 sites, check:",lab,"sets of classes in all; 9 *",lab,"=",9*lab,"=",np6,"*",len(o),"=",np6*len(o)); assert 9*lab==np6*len(o)
sg=1-2*((np.arange(1<<18)[:,None]>>np.arange(18))&1).astype(np.int8)
tot=0; ALL=[]
for A in c10:
    h=A[:18]; V=np.array([[1 if x>>i&1 else -1 for i in range(10)] for x in h],dtype=np.int8)
    good=sg[~(sg.astype(np.int16)@V).any(1)]
    sets=[tuple(x if e>0 else 1023^x for x,e in zip(h,r)) for r in good]
    f=classes(sets,10); tot+=len(f); ALL+=[sorted(B) for B in f]; sy=[isos(B,B,10,True) for B in f]; a=isos(A,A,10,True); assert sum(a//s for s in sy)==len(sets)
    print("class set with",a,"symmetries:",len(sets),"fair choices of signs,",len(f),"up to permutations, symmetries",sorted(sy),"",round(time.time()-t0),"s",flush=True)
print("laws with 18 patterns on 10 sites:",tot)

import json; json.dump(ALL,open("all21.json","w")); print("written all21.json",len(ALL))
