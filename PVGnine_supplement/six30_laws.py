"""python six30_laws.py FILE... : the laws left by six30_places.py. Integers and fractions only.
Every law is checked; then an isomorphism with a pair (plane, graph) of laws30.py is found and the number of the set of classes is returned."""
import io,contextlib,sys,pickle,os
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
sys.path.insert(0,os.environ.get('SUPP','.'))
with contextlib.redirect_stdout(io.StringIO()):
    from laws30 import O,G0,ALL,aut,act
from six30_places import patterns
num={}
for n,(p,sz) in enumerate(O):
    for g in aut: num[act(g,p)]=n
def iso(G):
    """a permutation of the nine points with image G0 of G"""
    def go(a):
        i=len(a)
        if i==9: return a
        for x in range(9):
            if x not in a and all((frozenset((i,j)) in G)==(frozenset((x,a[j])) in G0) for j in range(i)):
                r=go(a+[x])
                if r: return r
    return go([])
def number(Q):
    """Q: 30 pairs (mass in the unit 1/510, pattern). The number of the set of classes among the twelve, or a reason why it is another one"""
    if sorted(Counter(v for v,_ in Q).items())!=[(15,18),(20,12)]: return 'other masses'
    C={(i,j):sum(x[i]*x[j] for _,x in Q) for i,j in combinations(range(18),2)}; pr=[e for e in C if C[e]==2]
    if sorted(sum(pr,()))!=list(range(18)): return 'no nine pairs'
    a=[p[0] for p in pr]; b=[p[1] for p in pr]; s=[1]*9; L=[x for v,x in Q if v==20]; S=[x for v,x in Q if v==15]
    if any(x[a[i]]!=-x[b[i]] for x in L for i in range(9)): return 'pairs'
    sp={}
    for x in S:
        q=[i for i in range(9) if x[a[i]]!=x[b[i]]]
        if len(q)!=1: return 'split'
        sp.setdefault(q[0],[]).append(x)
    if any(len(sp.get(i,[]))!=2 for i in range(9)): return 'split'
    # choice of the site a_i or b_i in each pair such that every line pattern has three equal values of one sign and six of the other
    from itertools import product
    for t in product((1,-1),repeat=8):
        s=(1,)+t; pl=set()
        for x in L:
            u=[s[i]*x[a[i]] for i in range(9)]; m=[i for i in range(9) if u[i]==-1]
            if len(m)==6: m=[i for i in range(9) if u[i]==1]
            if len(m)!=3: break
            pl.add(frozenset(m))
        else:
            if len(pl)==12 and len({e for l in pl for e in combinations(sorted(l),2)})==36: break
    else: return 'no plane'
    G=None
    # x = r off the split pair; the sign of r is free for each j: choose signs such that the relation is symmetric
    R=[[0 if i==j else sp[j][0][a[i]] for i in range(9)] for j in range(9)]
    for z in product((1,-1),repeat=8):
        z=(1,)+z
        if all(z[i]*R[i][j]==z[j]*R[j][i] for i,j in combinations(range(9),2)):
            G=frozenset(frozenset((i,j)) for i,j in combinations(range(9),2) if z[i]*R[i][j]==1); g=iso(G)
            if g: return num.get(act(g,frozenset(pl)),'no number')
    return 'no graph'
def weights(A,n):
    v=[None]*n
    for r in A:
        c=[i for i in range(n) if r[i]]; assert len(c)==1 and r[c[0]]==1; v[c[0]]=r[-1]
    return v
def full(X,F,pos,A):
    k=len(X[0]); v=weights(A,k+len(F)); P=patterns(X,F,pos); w=[v[o] for o in range(k) for _ in range(3)]+v[k:]
    Q=[(3*a,tuple(x)) for a,x in zip(w,P) if a]
    assert len(Q)==30 and all(a>0 and a==int(a) for a,_ in Q) and sum(a for a,_ in Q)==510 and all(sum(x)==0 for _,x in Q)
    assert all(sum(a*x[i]*x[j] for a,x in Q)==(510 if i==j else -30) for i in range(18) for j in range(18)) and len({max(x,tuple(-a for a in x)) for _,x in Q})==30
    return [(int(a),x) for a,x in Q]
if __name__=='__main__':
    print('control: the twelve sets in a random order')
    import random; from laws30 import law; rng=random.Random(1)
    for n,(p,sz) in enumerate(O):
        q=list(range(18)); rng.shuffle(q); M=[(v,tuple(e*x[i] for i in q)) for v,x in law(p,G0) for e in [rng.choice((1,-1))]]; rng.shuffle(M); assert number(M)==n
    for f in sys.argv[1:]:
        L=pickle.load(open(f,'rb')); print(f,'laws',len(L),'number of the set of classes: how often',dict(Counter(number(full(*l)) for l in L)))
    print('size of the orbit of planes for each set',[sz for _,sz in O])
