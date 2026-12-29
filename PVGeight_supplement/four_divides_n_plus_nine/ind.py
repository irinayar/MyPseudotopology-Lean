# second method for 16 sites, 24 patterns: search over the symmetric integer matrices delta directly, block by block,
# without graphs lists: the vertex equation sum_j delta_ij=42, parity classes A,B, positive semidefinite T-2delta (floating point, tolerance), no use of the parity test.
import sys,time,numpy as np
from itertools import product
t=int(sys.argv[1]); v=int(sys.argv[3]); a,b=2*v+2*t,2*v-2*t; n=4*v; T=5+1/v; RS=10*v+2; t0=time.time(); lim=float(sys.argv[2])
# orderly-free search: canonical by sorted invariants only; site rows are added one at a time, distances to earlier sites
# state: list of sites (colour), matrix delta; first the sites of A, then those of B
import hashlib
def inv(D,c):
    n=len(c); h=[hash((c[i],)) for i in range(n)]
    for _ in range(3): h=[hash((h[i],tuple(sorted((D[i][j],h[j]) for j in range(n) if j!=i)))) for i in range(n)]
    return hash(tuple(sorted(h))),h
def iso(D1,h1,D2,h2):
    n=len(h1); used=[0]*n; mp=[]
    def rec(i):
        if i==n: return True
        for j in range(n):
            if not used[j] and h1[i]==h2[j] and all(D1[i][q]==D2[j][mp[q]] for q in range(i)):
                used[j]=1; mp.append(j)
                if rec(i+1): return True
                mp.pop(); used[j]=0
        return False
    return rec(0)
lvl=[([[0]],[1])]
for k in range(1,n):
    cn=1 if k<a else -1; new={}; cntn=0
    left=n-k-1; lA=max(0,a-k-1); lB=n-max(a,k+1)
    for D,c in lvl:
        R=np.array(D,dtype=float); rs=[sum(r) for r in D]
        G=T-2*R; L=np.linalg.pinv(G,rcond=1e-9); P=np.eye(k)-G@L
        ch=[(0,2,4) if c[i]==cn else (1,3) for i in range(k)]
        # remaining sum for each earlier site must be reachable
        ok=[]
        for i in range(k):
            lo=(lB if c[i]>0 else lA); hi=(4*lA+3*lB) if c[i]>0 else (3*lA+4*lB)
            ok.append([x for x in ch[i] if lo<=RS-rs[i]-x<=hi])
        C=np.array(list(product(*ok)),dtype=float) if k<=6 else None
        if C is None:
            C=np.array(list(product(*ok[:6])),dtype=float)
            for q in range(6,k):
                C=np.hstack([np.repeat(C,len(ok[q]),0),np.tile(np.array(ok[q],dtype=float)[:,None],(len(C),1))]) if ok[q] else C[:0]
                m=q+1
                if len(C)==0: break
                g=T-2*C; Lm=np.linalg.pinv(G[:m,:m],rcond=1e-9); Pm=np.eye(m)-G[:m,:m]@Lm
                C=C[(((g@Lm)*g).sum(1)<=T+1e-7)&((np.abs(g@Pm)).max(1)<1e-6)]
        if len(C)==0 or C.shape[1]!=k: continue
        g=T-2*C; C=C[(((g@L)*g).sum(1)<=T+1e-7)&((np.abs(g@P)).max(1)<1e-6)]
        for r in C.astype(int).tolist():
            # triangle inequalities
            E=[D[i]+[r[i]] for i in range(k)]+[r+[0]]; cc=c+[cn]; cntn+=1
            key,h=inv(E,cc); B=new.setdefault(key,[])
            if not any(iso(E,h,X,hx) for X,hx,_ in B): B.append((E,h,cc))
        if time.time()-t0>lim: print("time limit at sites",k+1); sys.exit()
    lvl=[(E,cc) for B in new.values() for E,h,cc in B]
    print("t",t,"sites",k+1,"structures",len(lvl),round(time.time()-t0,1),flush=True)
from scipy.optimize import linprog
from fractions import Fraction as Fr
import collections
res=collections.Counter()
for D,c in lvl:
    assert all(sum(r)==RS for r in D)
    rep=[i for i in range(n) if all(D[i][j] for j in range(i))]; sz=[D[i].count(0) for i in rep]; m=len(rep)
    # balanced patterns constant on blocks
    pt=[(1,)+y for y in product((1,-1),repeat=m-1)]; Y=np.array(pt); Y=Y[(Y@np.array(sz))==0]
    if len(Y)==0: res["no balanced pattern"]+=1; continue
    ij=[(i,j) for i in range(m) for j in range(i,m)]
    A=np.array([Y[:,i]*Y[:,j] for i,j in ij]); h=[T-2*D[rep[i]][rep[j]] for i,j in ij]
    r=linprog(np.zeros(len(Y)),A_eq=A,b_eq=h,method="highs"); res["LP status %d"%r.status]+=1
    if r.status!=2: print("  feasible:",[(c[i],z) for i,z in zip(rep,sz)],[[D[i][j] for j in rep] for i in rep],"used",int((r.x>1e-9).sum()) if r.x is not None else None)
print("t",t,"final",len(lvl),dict(res))
