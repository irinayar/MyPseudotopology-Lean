# n=4v, n+8 patterns, |A|=2v+2t, |B|=2v-2t, t>=0.  A-structures and B-structures (graph+sizes), then the joins between them.
import sys,time,numpy as np
sys.path.insert(0,".")
from g2 import ext,add,Bm
from g1 import canon,psd,mat,tri_free_sets
from g3 import canonw,lp
from collections import Counter,defaultdict
def allgraphs(v,K,conn):
    lvl={canon([0],[1])};out=list(lvl)
    for k in range(1,K):
        nx=set()
        for z in lvl:
            for s in ext(z,1,v,conn):
                w=add(z,s,1)
                if w not in nx and psd(mat(w[1],w[0],v)): nx.add(w)
        lvl=nx; out+=lvl
    return out
def structs(G,tot,q):
    """(adj,m,e): e_i=sum_nbrs m - m_i - q >= 0"""
    d={}
    for c,adj in G:
        k=len(adj)
        if k>tot: continue
        nb=[[j for j in range(k) if adj[i]>>j&1] for i in range(k)]
        if q>=0 and any(not x for x in nb): continue
        m=[0]*k
        def rec(i,left):
            if i==k:
                e=[sum(m[j] for j in nb[x])-m[x]-q for x in range(k)]
                if min(e)>=0: d.setdefault(canonw([1]*k,adj,m),(tuple(adj),tuple(m),tuple(e)))
                return
            for x in ([left] if i==k-1 else range(1,left-(k-1-i)+1)):
                m[i]=x; rec(i+1,left-x)
        rec(0,tot)
    return list(d.values())
def small(k):
    # integer test vectors: all with entries -1,0,1 if k<=9, else those with at most 5 nonzero entries
    if k<=9: return Bm(k)
    from itertools import combinations,product
    if k in SM: return SM[k]
    r=[np.zeros((1,k),np.int32)]
    for h in range(1,6):
        P=np.array([(1,)+x for x in product((1,-1),repeat=h-1)],dtype=np.int32)
        for S in combinations(range(k),h):
            z=np.zeros((len(P),k),np.int32); z[:,S]=P; r.append(z)
    SM[k]=np.vstack(r); return SM[k]
SM={}
import g2; _B=g2.Bm
g2.Bm=lambda k: _B(k) if k<=9 else both(k)
def both(k):
    if (k,2) not in SM: SM[k,2]=np.vstack([small(k),-small(k)])
    return SM[k,2]
def parity(adj,c,v):
    k=len(adj);M=np.array(mat(adj,c,v)); B=small(k); q=((B@M)*B).sum(1); S=B.sum(1)
    return bool((q>=np.where(S%2!=0,5*v+1,0)).all())
def joins(A,B):
    ka,kb=len(A[0]),len(B[0]); e=A[2]; f=list(B[2]); mA,mB=A[1],B[1]; row=[0]*ka
    subs=[[] for _ in range(ka)]
    ind=tri_free_sets(B[0])
    by=defaultdict(list)
    for s in ind: by[sum(mB[j] for j in range(kb) if s>>j&1)].append(s)
    def rec(i):
        if i==ka:
            if not any(f): yield tuple(row)
            return
        for s in by[e[i]]:
            if any(s>>j&1 and f[j]<mA[i] for j in range(kb)): continue
            if any(A[0][i]>>q&1 and row[q]&s for q in range(i)): continue   # no triangle
            for j in range(kb):
                if s>>j&1: f[j]-=mA[i]
            row[i]=s; yield from rec(i+1)
            for j in range(kb):
                if s>>j&1: f[j]+=mA[i]
    yield from rec(0)
def run(v,t,GA,GB):
    t0=time.time(); a=2*v+2*t; b=2*v-2*t
    SA=structs(GA,a,1+t); SB=structs(GB,b,1-t) if b else [((),(),())]
    print("v",v,"t",t,"A-structures",len(SA),"B-structures",len(SB),flush=True)
    cnt=Counter(); fin={}
    for A in SA:
        wa=sum(x*y for x,y in zip(A[1],A[2]))
        for B in SB:
            if sum(x*y for x,y in zip(B[1],B[2]))!=wa: continue
            cnt["pairs"]+=1; ka,kb=len(A[0]),len(B[0]); c=[1]*ka+[-1]*kb; seen=set()
            for r in joins(A,B):
                adj=[A[0][i]|r[i]<<ka for i in range(ka)]+[B[0][j]<<ka|sum(1<<i for i in range(ka) if r[i]>>j&1) for j in range(kb)]
                cnt["joins"]+=1
                M=np.array(mat(adj,c,v),dtype=float)
                if np.linalg.eigvalsh(M)[0]<-1e-6*v: cnt["not psd"]+=1; continue
                w=canonw(c,adj,A[1]+B[1])
                if w in seen: continue
                seen.add(w)
                if not parity(adj,c,v): cnt["parity"]+=1; continue
                fin[w]=1
    print("  ",dict(cnt),"left",len(fin),round(time.time()-t0,1),flush=True)
    R=Counter()
    for w in fin:
        x=lp(w,v) if len(w[0])<=17 else "too large"; R[x]+=1
        if x!="no balanced pattern" and x!="LP infeasible" or R[x]<=2: print("     ",x,w)
    print("  ",dict(R),round(time.time()-t0,1),flush=True); return fin
if __name__=="__main__":
    v=int(sys.argv[1]);t=int(sys.argv[2]); KA=int(sys.argv[3]); t0=time.time()
    GA=allgraphs(v,min(KA,2*v+2*t),True); GB=allgraphs(v,min(KA,2*v-2*t),t==0 and True) if 2*v>2*t else []
    print("graphs",len(GA),len(GB),round(time.time()-t0,1),flush=True); run(v,t,GA,GB)
