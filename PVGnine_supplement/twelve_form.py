# Boundary laws with 18 patterns on 12 sites of the forms (u,-u), (v,v).
import itertools
from fractions import Fraction as Fr
from collections import Counter
six=range(6); T=list(itertools.combinations(six,3)); cl=[t for t in T if 0 in t]
co=lambda t:tuple(k for k in six if k not in t)
pm=list(itertools.permutations(six)); act=lambda g,t:tuple(sorted(g[x] for x in t))
# laws with 10 patterns on 6 sites: one pattern of each class {x,-x}, every site + five times
D=set()
for c in itertools.product((0,1),repeat=10):
    d=[co(t) if e else t for t,e in zip(cl,c)]; n=Counter(k for t in d for k in t)
    if all(n[k]==5 for k in six): D.add(frozenset(d))
im=lambda g,d:frozenset(act(g,t) for t in d)
orb=[];left=set(D)
while left:
    d=next(iter(left)); o={im(g,d) for g in pm}; orb.append(len(o)); left-=o
print("sets of ten patterns:",len(D),"orbits",orb)
d0=sorted(D,key=sorted)[0]; H=[g for g in pm if im(g,d0)==d0]
# planes with 7 points, one point (6) removed
p7=list(itertools.permutations(range(7))); F=frozenset(tuple(sorted((i+q)%7 for q in (1,2,4))) for i in range(7))
pl={frozenset(act(g,t) for t in F) for g in p7}
def orbits(G):
    l=set(pl);o=[]
    while l:
        x=next(iter(l)); y={frozenset(act(tuple(g)+(6,),t) for t in x) for g in G}; o.append(y); l-=y
    return o
neg=frozenset(co(t) for t in d0); H2=[g for g in pm if im(g,d0) in (d0,neg)]
oo=orbits(H); print("symmetries of the ten patterns:",len(H),"with exchange:",len(H2),"planes:",len(pl),"orbits:",sorted(map(len,oo)),"with exchange:",sorted(map(len,orbits(H2))))
def law(plane):
    L={}
    for s in [tuple(range(7))]+list(plane):
        u=[1 if i in s else -1 for i in six]; L[tuple(u+[-a for a in u])]=Fr(3,44)
    for t in d0:
        v=[1 if i in t else -1 for i in six]; L[tuple(v+v)]=Fr(1,22)
    return L
for o in oo:
    L=law(sorted(o,key=sorted)[0]); assert len(L)==18 and sum(L.values())==1
    for i,j in itertools.combinations(range(12),2): assert sum(L[x]*x[i]*x[j] for x in L)==Fr(-1,11)
    assert all(sum(L[x]*x[i] for x in L)==0 for i in range(12)) and all(sum(x)==0 for x in L)
    agree={(i,j):sum(x[i]==x[j] for x in L) for i,j in itertools.combinations(range(12),2)}
    sy=0
    for g in H:
        for f in itertools.product((0,1),repeat=6):
            M={}
            for x,p in L.items():
                y=[0]*12
                for i in six:
                    a,b=x[i],x[i+6]
                    if f[i]: a,b=b,a
                    y[g[i]],y[g[i]+6]=a,b
                M[tuple(y)]=p
            sy+=M==L
    m3=Counter(44*sum(L[x]*x[i]*x[j]*x[k] for x in L) for i,j,k in itertools.combinations(range(12),3))
    print("orbit",len(o),"symmetries",sy,"agreements",Counter((v,j==i+6) for (i,j),v in agree.items()),"third",{str(a):b for a,b in sorted(m3.items())})
