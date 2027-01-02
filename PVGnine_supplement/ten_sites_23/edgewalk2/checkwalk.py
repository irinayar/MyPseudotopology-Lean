# Independent check of walk_out.json (second round: edges from the 5 new classes), written without the code of exact23.py / ends.py.
# For each of the 69 edges: (1) the stored endpoint weights are positive fractions summing to 1 on balanced 5-sets
# of 10 sites, every site has sign + with probability 1/2 and every pair with probability 2/9 (so the law is a
# boundary law); (2) the endpoint has 18 patterns whose 45 pair vectors (and the all-ones row) are linearly
# independent over Q (so it is a vertex); (3) the 22-pattern support T+add carries a law with all weights > 0
# (midpoint of the two ends), i.e. the edge is real; (4) the endpoint differs from its start vertex.
import json,sys
from fractions import Fraction as F
from itertools import combinations
V=list(combinations(range(10),5)); PAIRS=list(combinations(range(10),2))
def rank(rows):
    M=[list(r) for r in rows]; r=0; ncol=len(M[0]) if M else 0
    for c in range(ncol):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                f=M[i][c]/M[r][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        r+=1
    return r
def vec(x): s=V[x]; return [F(1)]+[F(int(i in s and j in s)) for i,j in PAIRS]
def isboundary(w):
    if any(p<=0 for p in w.values()) or sum(w.values())!=1: return False
    for i in range(10):
        if sum(p for x,p in w.items() if i in V[x])!=F(1,2): return False
    for i,j in PAIRS:
        if sum(p for x,p in w.items() if i in V[x] and j in V[x])!=F(2,9): return False
    return True
T18=json.load(open('T18.json'))+json.load(open('T18new.json')); res=json.load(open('walk_out.json'))['rounds'][0]
ok=0
for e in res['edges']:
    w={int(k):F(v) for k,v in e['weights'].items()}
    assert sorted(w)==sorted(e['end']) and len(w)==18 and isboundary(w)
    assert rank([vec(x) for x in w])==18
    T=T18[e['from']]; assert sorted(e['end'])!=sorted(T)
    # start vertex law on T: solve exactly (unique since vertex)
    S=T+e['add']; assert len(set(S))==22 and set(e['end'])<=set(S)
    ok+=1
# start laws: unique law on each T (rank 18), then the midpoint of start and end is positive on all 22 patterns
def solve(Tsup):
    # unknown weights w_x, x in Tsup: rows = 46 equations (total 1, pair sums 2/9); Gaussian elimination
    rows=[[vec(x)[k] for x in Tsup]+[F(1) if k==0 else F(2,9)] for k in range(46)]
    n=len(Tsup); M=rows; r=0; piv=[]
    for c in range(n):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; M[r]=[a/M[r][c] for a in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                f=M[i][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        piv.append(c); r+=1
    assert r==n and all(all(a==0 for a in M[i]) for i in range(r,len(M)))
    return {Tsup[c]:M[i][-1] for i,c in enumerate(piv)}
starts=[solve(T) for T in T18]
assert all(isboundary(s) for s in starts)
for e in res['edges']:
    s=starts[e['from']]; w={int(k):F(v) for k,v in e['weights'].items()}
    mid={x:(s.get(x,0)+w.get(x,0))/2 for x in set(s)|set(w)}
    assert len(mid)==22 and all(p>0 for p in mid.values())
    assert rank([vec(x) for x in mid])==21   # the laws on these 22 patterns form a segment: an edge
print('edges checked',ok,'from classes',sorted({e['from'] for e in res['edges']}),'all endpoints are 18-pattern vertex boundary laws; all midpoints have 22 patterns, rank 21 (edges)')
