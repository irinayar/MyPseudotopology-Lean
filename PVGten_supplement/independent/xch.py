# Independent check of PVGten Theorem 1.1: exchanges of four blocks on ten sites.
import json,sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from itertools import combinations
import classify as C
V=list(combinations(range(10),5)); MASK=[sum(1<<i for i in v) for v in V]; IDX={m:k for k,m in enumerate(MASK)}
PAIRS=list(combinations(range(10),2)); PI={p:k for k,p in enumerate(PAIRS)}
def pv(m): return [PI[(a,b)] for a,b in combinations([i for i in range(10) if m>>i&1],2)]
PV={m:pv(m) for m in MASK}
def exchanges(B):
    """all (Q,R): Q 4 blocks of B, R 4 blocks outside B, equal pair counts"""
    Bs=set(B); out=[]
    for Q in combinations(sorted(B),4):
        s=[0]*45
        for b in Q:
            for p in PV[b]: s[p]+=1
        cand=[m for m in MASK if m not in Bs and all(s[p]>0 for p in PV[m])]
        def rec(start,left,chosen):
            if left==0:
                if not any(s): out.append((Q,tuple(chosen)))
                return
            for k in range(start,len(cand)):
                m=cand[k]
                if all(s[p]>0 for p in PV[m]):
                    for p in PV[m]: s[p]-=1
                    chosen.append(m); rec(k+1,left-1,chosen); chosen.pop()
                    for p in PV[m]: s[p]+=1
        rec(0,4,[])
    return out
def act(p,B): return frozenset(sum(1<<p[i] for i in range(10) if b>>i&1) for b in B)
def findp(B1,B2):
    S2=set(B2)
    if not C.iso(list(B1),list(B2)): return None
    B1=list(B1); perm=[-1]*10; used=set()
    def ext(k):
        if k==10: return act(perm,B1)==frozenset(S2)
        for c in range(10):
            if c in used: continue
            perm[k]=c; used.add(c); m=(1<<(k+1))-1
            if all(sum(1<<perm[t] for t in range(k+1) if b>>t&1) in S2 for b in B1 if b&~m==0) and ext(k+1): return True
            used.discard(c)
        perm[k]=-1; return False
    return list(perm) if ext(0) else None
def auts(B):
    B=list(B); S=frozenset(B); res=[]
    import itertools
    pd=[[sum(1 for b in B if b>>i&1 and b>>j&1) for j in range(10)] for i in range(10)]
    p=[-1]*10; used=[False]*10
    def rec(k):
        if k==10:
            if act(p,B)==S: res.append(list(p))
            return
        for c in range(10):
            if used[c] or pd[c][c]!=pd[k][k] or any(pd[k][j]!=pd[c][p[j]] for j in range(k)): continue
            p[k]=c; m=(1<<(k+1))-1
            if all(sum(1<<p[t] for t in range(k+1) if b>>t&1) in S for b in B if b&~m==0 and b>>k&1):
                used[c]=True; rec(k+1); used[c]=False
            p[k]=-1
    rec(0); return res
def comp(p,q): return [p[q[i]] for i in range(10)]   # p after q
def inv(p):
    r=[0]*10
    for i,x in enumerate(p): r[x]=i
    return r
reps0=json.load(open('classes_out.json'))['perm']['reps']
R=[frozenset(MASK[x] for x in r) for r in reps0]
R.append(frozenset(1023^b for b in R[5])); R.append(frozenset(1023^b for b in R[9]))
T1=frozenset(MASK[x] for x in [11,21,40,45,58,68,83,109,124,136,150,154,175,178,199,223,232,246])
T4=frozenset(MASK[x] for x in [0,9,27,55,67,85,102,111,119,152,158,165,176,183,199,212,219,240])
print('T1 = rep 1:',T1==R[0],' T4 = rep 4:',T4==R[3])
for B in R:
    cnt=[0]*45
    for b in B:
        for p in PV[b]: cnt[p]+=1
    assert len(B)==18 and set(cnt)=={4}
for a in range(19):
    for b in range(a):
        assert findp(R[a],R[b]) is None
print('19 representatives: pair counts 4, pairwise inequivalent')
H=[auts(B) for B in R]; h=[len(x) for x in H]
E=[exchanges(B) for B in R]; d=[len(e) for e in E]
print('h =',h); print('d =',d)
NB=[]; adj=[set() for _ in range(19)]
for i in range(19):
    L=[]
    for Q,Rn in E[i]:
        N=(R[i]-frozenset(Q))|frozenset(Rn)
        for j in range(19):
            p=findp(N,R[j])
            if p is not None: break
        assert p is not None and act(p,N)==R[j]
        L.append((N,j,p)); adj[i].add(j)
    NB.append(L)
print('every neighbour matches a representative')
seen=set(); compos=[]
for s in range(19):
    if s in seen: continue
    st=[s]; c={s}
    while st:
        x=st.pop()
        for y in adj[x]:
            if y not in c: c.add(y); st.append(y)
    seen|=c; compos.append(sorted(c))
print('orbit graph components (1-based):',[[x+1 for x in c] for c in compos])
F=3628800
print('labelled supports',sum(F//x for x in h),' edges',sum(d[i]*F//h[i] for i in range(19))//2)
from sympy.combinatorics import Permutation, PermutationGroup
for c in compos:
    r=c[0]; f={r:list(range(10))}; q=[r]
    while q:
        i=q.pop(0)
        for N,j,p in NB[i]:
            if j not in f: f[j]=comp(f[i],inv(p)); q.append(j)
    gens=[]
    for i in c:
        for N,j,p in NB[i]: gens.append(comp(comp(f[i],inv(p)),inv(f[j])))
        for a in H[i]: gens.append(comp(comp(f[i],a),inv(f[i])))
    K=PermutationGroup([Permutation(g) for g in gens]).order()
    nv=sum(K//h[i] for i in c); ne=sum(d[i]*K//h[i] for i in c)//2
    print('part',[x+1 for x in c],'|K| =',K,' components',F//K,' size',nv,' edges',ne)
# direct labelled BFS of the small component
small=[c for c in compos if len(c)<10][0]; start=R[small[0]]
comp_=set([start]); st=[start]; ecount=0
while st:
    B=st.pop()
    for Q,Rn in exchanges(B):
        N=(B-frozenset(Q))|frozenset(Rn); ecount+=1
        if N not in comp_: comp_.add(N); st.append(N)
print('direct BFS of the small component: vertices',len(comp_),' edges',ecount//2)
