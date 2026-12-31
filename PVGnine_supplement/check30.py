"""Separate check that the twelve laws are different. Only the 30 x 18 matrices are used, nothing about planes or graphs.
The matrix C = sum of x x^T has C_ij = 2 for exactly nine pairs i,j, so every equivalence preserves these pairs. Take one site of each pair.
f_w(A) = sum over the classes of weight w of the product of x_i, i in A, for a set A of four of the nine sites.
A change of the site chosen in a pair changes signs; the product f(A)f(B)f(A+B), with A+B the symmetric difference, does not change.
Every site gets the multiset of these triples that contain it, and the colors of the sites are refined twice."""
import io,contextlib,hashlib
from collections import Counter
from itertools import combinations
with contextlib.redirect_stdout(io.StringIO()):
    from laws30 import O,law,G0
import random
h=lambda t:hashlib.sha256(repr(t).encode()).hexdigest()
def invariant(L):
    n=18; C=[[sum(x[i]*x[j] for _,x in L) for j in range(n)] for i in range(n)]
    pr=[(i,j) for i,j in combinations(range(n),2) if C[i][j]==2]; assert sorted(sum(pr,()))==list(range(n))
    rep=[p[0] for p in pr]; f={}
    for A in combinations(range(9),4):
        s={15:0,20:0}
        for v,x in L: 
            q=1
            for i in A: q*=x[rep[i]]
            s[v]+=q
        f[frozenset(A)]=(s[15],s[20])
    T=[]
    for A,B in combinations(f,2):
        D=A^B
        if len(D)==4 and D in f: T.append((A,B,D,h((f[A][1]*f[B][1]*f[D][1],))))
    c=['']*9
    for _ in range(3):
        d=[[] for _ in range(9)]
        for A,B,D,s in T:
            for a,b,e in ((A,B,D),(B,A,D),(D,A,B)):
                t=lambda S:(f[S][0],tuple(sorted(c[i] for i in S)))
                m=(s,t(a),tuple(sorted((t(b),t(e)))))
                for i in a: d[i].append(m)
        c=[h((c[i],sorted(d[i]))) for i in range(9)]
    return h(sorted(c)),sorted(Counter(c).values())
rng=random.Random(3)
def shuffled(L):
    p=list(range(18)); rng.shuffle(p); M=[]
    for v,x in L: e=rng.choice((1,-1)); M.append((v,tuple(e*x[i] for i in p)))
    rng.shuffle(M); return M
R=[]
for x,n in O:
    a=invariant(law(x,G0)); assert a==invariant(shuffled(law(x,G0))); R.append((n,a))
print('laws',len(R),'different invariants',len({a[0] for _,a in R}))
for n,a in sorted(R,key=lambda r:r[0]): print('orbit',n,'pairs of sites by color',a[1])
