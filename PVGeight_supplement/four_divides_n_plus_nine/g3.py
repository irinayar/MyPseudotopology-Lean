# n=4v, n+8 patterns, |A|=2v+2t, |B|=2v-2t, t>=0.  All block structures with sizes.
import sys,time,numpy as np
sys.path.insert(0,".")
from g2 import ext,add
from g1 import canon,psd,mat,tri_free_sets
from itertools import product
def sizes(adj,tot,t):
    """positive sizes m, sum tot, with excess e_i = sum_nbrs m - m_i - 1 - t >= 0"""
    k=len(adj); out=[]; m=[0]*k
    def rec(i,left):
        if i==k:
            if left: return
            e=[sum(m[j] for j in range(k) if adj[q]>>j&1)-m[q]-1-t for q in range(k)]
            if min(e)>=0: out.append((tuple(m),tuple(e)))
            return
        for x in range(1,left-(k-1-i)+1):
            if i==k-1 and x!=left: continue
            m[i]=x; rec(i+1,left-x)
    rec(0,tot); return out
def run(v,t,L,log):
    a=2*v+2*t;b=2*v-2*t; res=[]; t0=time.time(); nst=0
    for c0,adj0 in L:
        k=len(adj0)
        if k>a: continue
        S=sizes(adj0,a,t); seen=set(); S2=[]
        for m,e in S:   # up to symmetry of the graph: use canonical form of the graph with sizes as colours
            z=canon(list(adj0),[1]*k) if k==1 else None
            S2.append((m,e))
        if not S2: continue
        S2=dedup(adj0,S2)
        ex0=[s for s in ext((c0,adj0),-1,v)]
        for m,e in S2:
            nst+=1
            # candidates N: subset of A allowed, with e_i>0 on N
            stack=[]
            def rec(adj,c,mm,left,ee,last):
                if left==0:
                    if any(ee): return
                    K=len(adj)
                    for j in range(k,K):
                        nA=sum(mm[i] for i in range(k) if adj[j]>>i&1); nB=sum(mm[i] for i in range(k,K) if adj[j]>>i&1)
                        if nB!=nA+mm[j]+1-t: return
                    if psd(mat(adj,c,v)): res.append((tuple(c),tuple(adj),tuple(mm)))
                    return
                K=len(adj)
                for s in ext((c,adj),-1,v):
                    N=s&((1<<k)-1)
                    if any(N>>i&1 and ee[i]<=0 for i in range(k)): continue
                    mx=min([left]+[ee[i] for i in range(k) if N>>i&1])
                    for z in range(1,mx+1):
                        if (N,z)<last: continue
                        rec([x|((1<<K) if s>>i&1 else 0) for i,x in enumerate(adj)]+[s],list(c)+[-1],mm+[z],left-z,[ee[i]-(z if N>>i&1 else 0) for i in range(k)],(N,z))
            rec(list(adj0),list(c0),list(m),b,list(e),(-1,0))
    out={}
    for c,adj,m in res: out[canonw(c,adj,m)]=(c,adj,m)
    print("v",v,"t",t,"A structures",nst,"left",len(out),round(time.time()-t0,1),flush=True,file=log)
    return list(out)
def canonw(c,adj,m):
    # colours with sizes: encode the colour as sign*(size), canon uses only the sign, so refine by hand through leaves count
    n=len(adj); best=None
    def refine(col):
        while True:
            key=[(col[i],tuple(sorted(col[j] for j in range(n) if adj[i]>>j&1))) for i in range(n)]
            o={k:r for r,k in enumerate(sorted(set(key)))}; new=[o[k] for k in key]
            if len(o)==len(set(col)): return new
            col=new
    def rec(col):
        nonlocal best
        col=refine(col); cl={}
        for i,x in enumerate(col): cl.setdefault(x,[]).append(i)
        big=[x for x in sorted(cl) if len(cl[x])>1]
        if not big:
            p=sorted(range(n),key=lambda i:col[i]); pos={q:i for i,q in enumerate(p)}
            z=(tuple(c[q]*m[q] for q in p),tuple(sum(1<<pos[j] for j in range(n) if adj[q]>>j&1) for q in p))
            if best is None or z<best: best=z
            return
        x=big[0]; seen=[]
        for i in cl[x]:
            if any((adj[i]&~(1<<j))==(adj[j]&~(1<<i)) for j in seen): continue
            seen.append(i); rec([2*y+(1 if k!=i and y==x else 0) for k,y in enumerate(col)])
    u=sorted(set((-c[i],m[i]) for i in range(n))); rec([u.index((-c[i],m[i])) for i in range(n)]); return best
def dedup(adj,S):
    d={}
    for m,e in S: d.setdefault(canonw([1]*len(adj),adj,m),(m,e))
    return list(d.values())
def pats(z):
    sz,adj=z; n=len(sz); a=[abs(x) for x in sz]
    ys=np.array(list(product((1,-1),repeat=n-1)),dtype=np.int32).reshape(-1,n-1) if n>1 else np.zeros((1,0),int)
    ys=np.hstack([np.ones((len(ys),1),int),ys]); return ys[(ys@np.array(a))==0]
def lp(z,v):
    from scipy.optimize import linprog
    sz,adj=z; n=len(sz); Y=pats(z)
    if len(Y)==0: return "no balanced pattern"
    c=[1 if x>0 else -1 for x in sz]; rows=[];rhs=[]
    for i in range(n):
        for j in range(i,n):
            d=0 if i==j else (4 if adj[i]>>j&1 else 2) if c[i]==c[j] else (1 if adj[i]>>j&1 else 3)
            rows.append(Y[:,i]*Y[:,j]); rhs.append(5+1/v-2*d)
    r=linprog(np.zeros(len(Y)),A_eq=np.array(rows),b_eq=rhs,method="highs")
    return "LP infeasible" if r.status==2 else "LP feasible" if r.status==0 else "LP ?%d"%r.status
if __name__=="__main__":
    v=int(sys.argv[1]);t=int(sys.argv[2]); L=eval(open("A.txt").read()) if v==4 else eval(open("A5.txt").read()); L=[z for z in L if len(z[1])<=int(sys.argv[3])]
    R=run(v,t,L,sys.stdout); from collections import Counter; C=Counter()
    for z in R:
        r=lp(z,v); C[r]+=1
        if r=="LP feasible" or len(R)<6: print("  ",r,z)
    print(dict(C),flush=True)
