"""Which groups of order n (16 or 8) preserve a law from the construction, and how many such laws does each of them preserve?
For a law with the group A and a subgroup G of order n: the number of laws of this kind that a fixed copy of G preserves is |N(G)| * #{subgroups of A conjugate to G in S_18} / |A|."""
import os,sys,io,contextlib
if not __debug__: raise SystemExit('do not use python -O: the checks would be skipped')
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from groups import *
from groups_test import invariant
from math import factorial
from fractions import Fraction as F
with contextlib.redirect_stdout(io.StringIO()): import laws30 as L
def normorder(g,ch):
    pr=g.perms(ch); stab=lambda x:frozenset(k for k in range(g.n) if pr[k][x]==x)
    orb=[]; seen=set()
    for x in range(18):
        if x not in seen: o=sorted({p[x] for p in pr}); seen|=set(o); orb.append(o)
    st=[{stab(x) for x in o} for o in orb]; c=1
    for i,m in Counter(ch).items():
        k=ch.index(i); s=stab(orb[k][0]); w=sum(stab(x)==s for x in orb[k]); c*=w**m*factorial(m)       # automorphisms of one orbit, and exchanges of isomorphic orbits
    key=lambda t:sorted(map(sorted,t)); want=sorted(key(t) for t in st)
    lift=sum(sorted(key({frozenset(a[k] for k in H) for H in t}) for t in st)==want for a in g.auts())
    return c*lift
def subgroups(A,n):
    "all subgroups of order n of the permutation group A, built by adding normalizing elements"
    e=tuple(range(18)); inv=lambda p:tuple(sorted(range(18),key=p.__getitem__)); S={frozenset([e])}; k=1
    while k<n:
        T=set()
        for K in S:
            for g in A:
                if g not in K and pm(g,g) in K and all(pm(pm(inv(g),x),g) in K for x in K): T.add(K|{pm(x,g) for x in K})
        S=T; k*=2
    return S
if __name__=='__main__':
    n=int(sys.argv[1]); T=G16 if n==16 else G8
    lst=[(nm,g,r) for nm,els in T.items() for g in [Grp(els)] for r in g.actions(18,6)[0]]; where={}
    for k,(nm,g,r) in enumerate(lst): where.setdefault(invariant(g.perms(r)),[]).append(k)
    exp=Counter(); sets={}
    for s,(plane,size) in enumerate(sorted(L.O,key=lambda t:t[1])):
        A=[tuple(g[i%9]+9*((i//9)^b) for i in range(18)) for g in L.aut if L.act(g,plane)==plane for b in (0,1)]
        if len(A)%n: continue
        c=Counter()
        for G in subgroups(A,n): w=where[invariant(sorted(G))]; assert len(w)==1,w; c[w[0]]+=1
        print('set',s+1,'group of order',len(A),'subgroups',dict(sorted(c.items())))
        for k,m in c.items(): exp[k]+=F(normorder(lst[k][1],lst[k][2])*m,len(A)); sets.setdefault(k,[]).append(s+1)
    for k in sorted(exp): print('group',k,lst[k][0],'sets',sets[k],'laws expected',exp[k])
