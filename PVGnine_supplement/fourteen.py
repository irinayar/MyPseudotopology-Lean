# The laws with 22 classes on 14 sites: checks for the classification.
# A law is given by a 7x7 matrix C (a regular tournament in which two sites have exactly
# one common successor) and a projective plane with 7 points.
import itertools
from fractions import Fraction as Fr
from collections import Counter
pts=range(7); tri=list(itertools.combinations(pts,3))
# 1. all matrices C: zero diagonal, +-1 elsewhere, row sums 0, two rows have the product -1
rows=[[t for t in tri if i not in t] for i in pts]
def prod(i,s,j,t):
    f=lambda a,u,k:0 if k==a else (1 if k in u else -1)
    return sum(f(i,s,k)*f(j,t,k) for k in pts)
Cs=[]
def rec(c):
    i=len(c)
    if i==7: Cs.append(tuple(c)); return
    for t in rows[i]:
        if all(prod(j,c[j],i,t)==-1 for j in range(i)): rec(c+[t])
rec([])
print("matrices C:",len(Cs),"all skew:",all((j in c[i])!=(i in c[j]) for c in Cs for i in pts for j in range(i)))
pm=list(itertools.permutations(pts))
act=lambda g,t:tuple(sorted(g[x] for x in t))
def actC(g,c):
    d=[None]*7
    for i in pts: d[g[i]]=act(g,c[i])
    return tuple(d)
C0=tuple(tuple(sorted((i+q)%7 for q in (1,2,4))) for i in pts); neg=lambda c:tuple(tuple(k for k in pts if k!=i and k not in c[i]) for i in pts)
assert C0 in Cs
orb={actC(g,C0) for g in pm}; G=[g for g in pm if actC(g,C0)==C0]; G2=[g for g in pm if actC(g,C0) in (C0,neg(C0))]
print("one class:",orb==set(Cs),"symmetries of C:",len(G),"of {C,-C}:",len(G2))
# 2. all planes
pl=set(); F0=frozenset(C0)
for g in pm: pl.add(frozenset(act(g,t) for t in F0))
assert all(len(set(a)&set(b))==1 for f in pl for a,b in itertools.combinations(f,2))
def orbits(H):
    left=set(pl);o=[]
    while left:
        x=next(iter(left)); y={frozenset(act(g,t) for t in x) for g in H}; o.append(y); left-=y
    return o
o1,o2=orbits(G),orbits(G2)
print("planes:",len(pl),"orbits for patterns:",sorted(map(len,o1)),"orbits for classes:",sorted(map(len,o2)))
# 3. the laws
def law(C,plane):
    L={}
    for s in [tuple(pts)]+list(plane):
        u=[1 if i in s else -1 for i in pts]; L[tuple(u+[-a for a in u])]=Fr(3,52)
    for j in pts:
        for e in (1,-1):
            v=[1 if k in C[j] else -1 for k in pts]; a=v[:];b=v[:];a[j]=e;b[j]=-e; L[tuple(a+b)]=Fr(1,26)
    return L
inv=Counter()
for o in o1:
    L=law(C0,sorted(o,key=sorted)[0]); T=list(L); assert len(T)==22 and sum(L.values())==1
    assert all(sum(x)==0 for x in T) and all(sum(L[x]*x[i] for x in T)==0 for i in range(14))
    for i,j in itertools.combinations(range(14),2):
        assert sum(L[x]*x[i]*x[j] for x in T)==Fr(-1,13)
        assert sum(x[i]==x[j] for x in T)==(12 if j==i+7 else 10)
    assert len({max(x,tuple(-a for a in x)) for x in T})==22
    d=sum(max(0,L[x]-Fr(1,22)) for x in T); assert d==Fr(14,143)
    m3=Counter(abs(sum(L[x]*x[i]*x[j]*x[k] for x in T)) for i,j,k in itertools.combinations(range(14),3))
    sg=Counter(sum(L[x]*x[i]*x[j]*x[k] for x in T) for i,j,k in itertools.combinations(range(14),3))
    m4=Counter(sum(L[x]*x[i]*x[j]*x[k]*x[l] for x in T) for i,j,k,l in itertools.combinations(range(14),4))
    key=(tuple(sorted(sg.items())),tuple(sorted(m4.items()))); inv[key]+=1
    print("orbit",len(o),"distance",d,"triples of sites by 26*E(xyz):",{int(26*a) if (26*a).denominator==1 else str(26*a):b for a,b in sorted(sg.items())})
print("different lists of third and fourth moments:",len(inv))
# 4. numbers of symmetries (permutations of the sites that keep the law)
def image(L,g,f):
    M={}
    for x,p in L.items():
        y=[0]*14
        for i in pts:
            a,b=x[i],x[i+7]
            if f[i]<0: a,b=b,a
            y[g[i]],y[g[i]+7]=a,b
        M[tuple(y)]=p
    return M
print("symmetries:",[(len(o),sum(image(L,g,f)==L for L in [law(C0,sorted(o,key=sorted)[0])] for g in G for f in itertools.product((1,-1),repeat=7))) for o in o1])
# elements of G and G2 by the number of planes they fix
fix=lambda g:sum(frozenset(act(g,t) for t in x)==x for x in pl)
print("fixed planes, G:",Counter(map(fix,G)),"others:",Counter(fix(g) for g in G2 if g not in set(G)))
