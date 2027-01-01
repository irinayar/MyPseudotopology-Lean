"""python six30_supports.py : sets of fixed classes up to permutations of the six cycles; stabilizers; exchangeable neighbouring rows."""
from itertools import combinations,permutations,product
E=[e for e in product((1,-1),repeat=6) if e[0]==1 and sum(e)==0]
G=list(permutations(range(6))); nz=lambda e:e if e[0]==1 else tuple(-a for a in e)
act=lambda g,S:frozenset(nz(tuple(e[g[j]] for j in range(6))) for e in S)
def reps(f):
    X={frozenset(c) for c in combinations(E,f)}; R=[]
    while X:
        x=next(iter(X)); o={act(g,x) for g in G}; X-=o; best=None
        for y in sorted(map(sorted,o)):
            y=frozenset(y); st=[g for g in G if act(g,y)==y]
            tw=[int(r>1 and act(tuple(r if i==r-1 else r-1 if i==r else i for i in range(6)),y)==y) for r in range(6)]
            orb=sorted({g[0] for g in st}); b=(sum(tw[:5]),len(orb),tw)
            if best is None or b>best[0]: best=(b,sorted(y),tw,orb,len(st),len(o))
        R.append(best[1:])
    return sorted(R)
if __name__=='__main__':
    for f in (9,6,3,0):
        for y,tw,orb,st,n in reps(f): print(f,'orbit',n,'stabilizer',st,'neighbours',tw,'orbit of the first cycle',orb,[''.join('-+'[a>0] for a in e) for e in y])
