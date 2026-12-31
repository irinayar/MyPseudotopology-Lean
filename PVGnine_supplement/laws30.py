"""Laws with 30 classes on 18 sites built from two structures on nine pairs of sites. Integers only.
Point set Z_3^2. A plane is a set of twelve lines (three points each, two points in one line). A graph is a Paley graph: union of two parallel classes of a plane."""
from itertools import permutations,combinations,product
from collections import Counter
pts=[(a,b) for a in range(3) for b in range(3)]; idx={p:i for i,p in enumerate(pts)}
def cls(d): return frozenset(frozenset(idx[((a+t*d[0])%3,(b+t*d[1])%3)] for t in range(3)) for a,b in pts)
C4=[cls(d) for d in ((0,1),(1,0),(1,1),(1,2))]                      # four parallel classes
def edges(cl): return frozenset(e for c in cl for l in c for e in map(frozenset,combinations(sorted(l),2)))
plane0=frozenset(l for c in C4 for l in c); G0=edges(C4[:2]); ALL=edges(C4)
act=lambda p,S:frozenset(frozenset(p[i] for i in l) for l in S)
planes=set(); graphs=set()
for p in permutations(range(9)):
    if p[0]<p[1]<p[2] or True:
        planes.add(act(p,plane0)) if len(planes)<840 else None
        graphs.add(act(p,G0)) if len(graphs)<5040 else None
    if len(planes)==840 and len(graphs)==5040: break
print('planes',len(planes),'Paley graphs',len(graphs))
aut=[p for p in permutations(range(9)) if act(p,G0) in (G0,ALL-G0)]; aut1=[p for p in aut if act(p,G0)==G0]
print('automorphisms of the graph',len(aut1),'with exchange of graph and complement',len(aut))
def orbits(X,G):
    X=set(X); out=[]
    while X:
        x=next(iter(X)); o={act(g,x) for g in G}; X-=o; out.append((x,len(o)))
    return out
def law(plane,G):
    """twelve patterns (u,-u) with u=-1 on a line, eighteen patterns with one split pair"""
    L=[]
    for l in sorted(map(sorted,plane)):
        u=[-1 if i in l else 1 for i in range(9)]; L.append((20,tuple(u+[-a for a in u])))
    for j in range(9):
        r=[0 if i==j else (1 if frozenset((i,j)) in G else -1) for i in range(9)]
        for e in (1,-1): a=r[:]; b=r[:]; a[j]=e; b[j]=-e; L.append((15,tuple(a+b)))
    return L
def check(L):
    "weights in the unit 1/510: moments of a boundary law, number of classes"
    assert sum(v for v,_ in L)==510 and all(sum(x)==0 for _,x in L)
    assert all(sum(v*x[i]*x[j] for v,x in L)==(510 if i==j else -30) for i in range(18) for j in range(18))
    c={max(x,tuple(-a for a in x)) for _,x in L}; assert len(c)==30; return c
O=orbits(planes,aut); print('laws with 30 classes from pairs (plane, graph up to complement):',len(O),'orbit sizes',sorted(n for _,n in O),'sum',sum(n for _,n in O))
def inv(plane): # invariant: common lines with the plane of G0, numbers of edges of G0 on the lines
    return (len(plane&plane0),tuple(sorted(Counter(sum(frozenset(e) in G0 for e in combinations(l,2)) for l in plane).items())))
for x,n in sorted(O,key=lambda t:t[1]): check(law(x,G0)); print(n,144//n,inv(x))
if __name__=='__main__':
    # laws with 30 patterns: signs of the twelve patterns such that all bits are fair
    def signs(plane):
        pl=sorted(map(sorted,plane)); U=[[-1 if i in l else 1 for i in range(9)] for l in pl]; out=[]
        for s in product((1,-1),repeat=11):
            s=(1,)+s
            if all(sum(a*u[i] for a,u in zip(s,U))==0 for i in range(9)): out.append(s)
        return pl,out
    pl,sg=signs(plane0); print('fair choices of signs up to a common sign',len(sg))
    for s in sg:
        neg=[l for a,l in zip(s,pl) if a<0]; assert any(frozenset(map(frozenset,neg)) in (a|b,plane0-a-b) for a,b in combinations(C4,2))
    half=[min((g,ALL-g),key=lambda q:sorted(map(sorted,q))) for g in graphs]; half=set(half); print('graphs up to complement',len(half))
    def orb2(G,X,cn):
        X=set(X); r=[]
        while X:
            x=next(iter(X)); o={cn(act(g,x)) for g in G}; X-=o; r.append(len(o))
        return r
    cn=lambda q:min((q,ALL-q),key=lambda q:sorted(map(sorted,q)))
    r=orb2(aut1,half,cn); print('laws with 30 patterns up to permutations of the sites:',len(r),'sum',sum(r)); r=orb2(aut,half,cn); print('and up to exchanging every pattern with its opposite:',len(r),'sum',sum(r))
    # the same numbers of orbits with the lemma of Burnside
    fix=lambda G,X,f:sum(sum(f(act(g,x))==x for x in X) for g in G)
    a,b,c=fix(aut,planes,lambda x:x),fix(aut1,half,cn),fix(aut,half,cn); assert a%144==b%72==c%144==0
    print('Burnside:',a//144,b//72,c//144)
    # every plane with every fair choice of signs gives a law with 30 patterns
    cnt=0
    for x,_ in O:
        p2,ss=signs(x); assert p2==sorted(map(sorted,x)) and len(ss)==3
        for s in ss:
            for t in (1,-1):
                for r in (1,-1):
                    L=law(x,G0); L=[(v,tuple(r*s[k]*a for a in y)) for k,(v,y) in enumerate(L[:12])]+[(v,tuple(t*a for a in y)) for v,y in L[12:]]
                    check(L); assert all(sum(v*y[i] for v,y in L)==0 for i in range(18)); cnt+=1
    print('laws with 30 patterns tested, all bits fair:',cnt)
    # other choices of signs do not work: one plane, all 2^12 signs of the twelve patterns, all sums compared with the eighteen others
    from itertools import product as pr
    U=[[-1 if i in l else 1 for i in range(9)] for l in sorted(map(sorted,plane0))]
    sums=Counter(tuple(sum(a*u[i] for a,u in zip(s,U)) for i in range(9)) for s in pr((1,-1),repeat=12))
    print('sign choices with sum 0:',sums[(0,)*9],'(four parallel classes, two of each sign: 6)')
