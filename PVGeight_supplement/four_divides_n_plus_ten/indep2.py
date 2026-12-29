# independent check of Step 4 for 16 sites, without lattices: distinct rows of K form a graph with blocks.
# Search all K (entries 0,1,2, diagonal 2, row sum 7, PSD) component by component: connected graph of 'K>0'.
import numpy as np, time, sys
r=7; n=16
worst=[-9.0,9.0]
def psd(K):
    l=np.linalg.eigvalsh(K)[0]
    if l>-1e-9: worst[1]=min(worst[1],l); return True
    worst[0]=max(worst[0],l); return False
# grow block graphs: blocks b_i with sizes m_i, edges 1; sum_j K_ij m_j = r  (2 m_i + sum_{nbr} m_j = 7)
from itertools import product
def canon(A,m):
    k=len(m); col=[(m[i],sum(m[j] for j in range(k) if A[i][j])) for i in range(k)]
    for _ in range(4): col=[hash((col[i],tuple(sorted(col[j] for j in range(k) if A[i][j])))) for i in range(k)]
    return tuple(sorted(col))
found={}
def isom(a,b):
    import networkx as nx
    def g(x):
        G=nx.Graph(); A,m=x
        for i in range(len(m)): G.add_node(i,m=m[i])
        G.add_edges_from((i,j) for i in range(len(m)) for j in range(i) if A[i][j]); return G
    return nx.is_isomorphic(g(a),g(b),node_match=lambda u,v:u['m']==v['m'])
lev=[([[0]],(m,)) for m in (1,2,3)]; t=time.time(); comps={}
k=1
while lev:
    nxt={}
    for A,m in lev:
        need=[r-2*m[i]-sum(m[j] for j in range(len(m)) if A[i][j]) for i in range(len(m))]
        if all(x==0 for x in need): comps.setdefault(sum(m),[]).append((A,m)); continue
        if min(need)<0 or sum(m)>=n: continue
        i0=next(i for i,x in enumerate(need) if x>0)   # attach a new block to the first unsatisfied block
        K=2*np.eye(len(m))+np.array(A)
        for s in range(1,min(3,need[i0],n-sum(m))+1):
            for bits in product((0,1),repeat=len(m)):
                if not bits[i0] or any(b and need[j]<s for j,b in enumerate(bits)): continue
                if 2*s+sum(m[j] for j,b in enumerate(bits) if b)>r: continue
                K2=np.zeros((len(m)+1,)*2); K2[:-1,:-1]=K; K2[-1,-1]=2; K2[-1,:-1]=bits; K2[:-1,-1]=bits
                if not psd(K2): continue
                B=[list(A[i])+[bits[i]] for i in range(len(m))]+[list(bits)+[0]]; mm=m+(s,)
                key=canon(B,mm); L=nxt.setdefault(key,[])
                if not any(isom((B,mm),y) for y in L): L.append((B,mm))
    lev=[x for L in nxt.values() for x in L]; k+=1; print(k,'blocks',len(lev),round(time.time()-t),'s',flush=True)
print({s:len(v) for s,v in sorted(comps.items())})
for s,v in comps.items():
    for A,m in v: print(s,m,[sum(x) for x in A])

print('largest rejected least eigenvalue',worst[0],'smallest accepted',worst[1])
