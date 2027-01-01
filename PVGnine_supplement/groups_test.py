"""Test of the lists in groups.py: groups of order 2n are also made from groups K of order n by adding a random element g of the normalizer with g^2 in K.
Every group that is found this way must have an invariant that occurs in the list, and all invariants of the list should be found."""
import os,sys,random
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from groups import *
from normal import normalizer
def cyc(p):
    s=set(); o=[]
    for i in range(18):
        if i not in s:
            k=0;j=i
            while j not in s: s.add(j); j=p[j]; k+=1
            o.append(k)
    return tuple(sorted(o))
def invariant(G):
    S=set(G); cy={p:cyc(p) for p in G}; orb=[]; seen=set()
    for i in range(18):
        if i not in seen: o=frozenset(p[i] for p in G); seen|=o; orb.append(o)
    loc=lambda o:(len(o),tuple(sorted((cy[p],sum(p[x]==x for x in o)) for p in G)))      # orbit: how many of its sites every element fixes
    tab=tuple(sorted((cy[p],tuple(sorted((len(o),sum(p[x]==x for x in o)) for o in orb)),cy[pm(p,p)]) for p in G))
    com=sum(pm(p,q)==pm(q,p) for p in G for q in G)
    prs=set(); cnt=Counter()
    for i in range(18):
        for j in range(i+1,18):
            if (i,j) not in prs: o={tuple(sorted((p[i],p[j]))) for p in G}; prs|=o; cnt[len(o)]+=1
    return hash((tab,tuple(sorted(loc(o) for o in orb)),com,tuple(sorted(cnt.items()))))
if __name__=='__main__':
    random.seed(7); steps=int(sys.argv[1])
    for lo,T,U in ((4,G4,G8),(8,G8,G16)):
        want=Counter()
        for els in U.values():
            g=Grp(els)
            for r in g.actions(18,6)[0]: want[invariant(g.perms(r))]+=1
        got=Counter(); bad=0
        for els in T.values():
            g=Grp(els); au=g.auts()
            for r in g.actions(18,6)[0]:
                K=g.perms(r); KS=set(K); gens=normalizer(g,r,au); gens+= [tuple(sorted(range(18),key=p.__getitem__)) for p in gens]; x=tuple(range(18))
                for _ in range(steps):
                    for _ in range(3): x=pm(x,random.choice(gens))
                    y=x
                    while pm(y,y) not in KS and y not in KS:     # a power whose square is in K
                        z=pm(y,y); o=1; w=z
                        while w not in KS: w=pm(w,z); o+=1
                        if o%2: y=None; break
                        y=z
                    if y is None or y in KS: continue
                    G=K+[pm(k,y) for k in K]
                    if any(sum(p[i]==i for i in range(18))>6 for p in G if p!=tuple(range(18))): continue
                    v=invariant(G); got[v]+=1; bad+=v not in want
        print('order',2*lo,'groups in the list',sum(want.values()),'different invariants',len(want),'found again',len(set(want)&set(got)),'groups made',sum(got.values()),'not in the list',bad,flush=True)
