# connected graphs G on <=8 vertices with 2I+A positive definite; c=(2I+A)^{-1}1; keep value 1^T c when c>0
from fractions import Fraction as F
from itertools import permutations
import sys,time
def solve(adj,k):
    M=[[F(2 if i==j else (adj[i]>>j&1)) for j in range(k)]+[F(1)] for i in range(k)]
    for i in range(k):
        if M[i][i]<=0: return None
        p=M[i][i]; M[i]=[x/p for x in M[i]]
        for j in range(k):
            if j!=i and M[j][i]!=0:
                f=M[j][i]; M[j]=[a-f*b for a,b in zip(M[j],M[i])]
    return [M[i][k] for i in range(k)]
def canon(adj,k):
    col=[bin(a).count('1') for a in adj]
    for _ in range(3):
        sig=[(col[i],tuple(sorted(col[j] for j in range(k) if adj[i]>>j&1))) for i in range(k)]
        m={s:i for i,s in enumerate(sorted(set(sig)))}; col=[m[s] for s in sig]
    best=[None]
    order=[]
    def rec(order,rows,left):
        d=len(order)
        if best[0] is not None and tuple(rows)>best[0][:d]: return
        if not left:
            if best[0] is None or tuple(rows)<best[0]: best[0]=tuple(rows)
            return
        mc=min(col[v] for v in left)
        c=[]
        for v in left:
            if col[v]==mc:
                c.append((sum(1<<i for i,u in enumerate(order) if adj[v]>>u&1),v))
        mn=min(c)[0]
        for r,v in c:
            if r==mn: rec(order+[v],rows+[(mc,r)],[u for u in left if u!=v])
    rec([],[],list(range(k)))
    return best[0]
lev=[(0,)]; vals={}
def note(adj,k):
    c=solve(adj,k)
    if min(c)>0: vals.setdefault(sum(c),[]).append((k,adj))
note((0,),1)
for k in range(1,8):
    seen={}
    for g in lev:
        for mask in range(1,1<<k):
            adj=tuple(a|((mask>>i&1)<<k) for i,a in enumerate(g))+(mask,)
            if solve(adj,k+1) is None: continue
            ck=canon(adj,k+1)
            if ck not in seen: seen[ck]=adj; 
    lev=list(seen.values()); print(k+1,len(lev),flush=True)
    for a in lev: note(a,k+1)
hv={F(p*q,p+q) for p in range(1,10) for q in range(p,10)}
for v in sorted(vals): print(v,float(v),len(vals[v]),"h" if v in hv else "EXC")
import pickle; pickle.dump(vals,open("vals.pkl","wb"))
