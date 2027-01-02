# Certificates for the classes of the 61 second-round endpoints (walk_out.json): for each edge find a site
# permutation p (and a sign flag) that maps the endpoint's 18 five-sets onto those of its class representative,
# then check the certificate by plain set arithmetic (independent of the search).
import json,sys
sys.path.insert(0,'.')
import classify as C
from itertools import combinations
V=list(combinations(range(10),5))
L=json.load(open('walk_out.json')); reps=L['reps']; R=L['rounds'][0]['edges']
def findp(B1,B2):
    # a site permutation p with {p(b)} = B2, by backtracking; classify.iso is used first to skip hopeless pairs
    S2=set(B2); n=10
    if not C.iso(B1,B2): return None
    perm=[-1]*n; used=set()
    def extend(k):
        if k==n:
            return all(sum(1<<perm[i] for i in range(n) if (b>>i)&1) in S2 for b in B1)
        for c in range(n):
            if c in used: continue
            perm[k]=c; used.add(c)
            # partial check: blocks entirely inside assigned sites map into S2
            m=(1<<(k+1))-1
            if all(sum(1<<perm[t] for t in range(k+1) if (b>>t)&1) in S2 for b in B1 if b&~m==0) and extend(k+1): return True
            used.discard(c); perm[k]=-1
        return False
    return list(perm) if extend(0) else None
out=[];bad=0
for e in R:
    j=e['end_class']; B1=C.masks(e['end']); B2=C.masks(reps[j])
    p=findp(B1,B2); sign=0
    if p is None: p=findp(C.comp(B1),B2); sign=1
    assert p is not None
    # independent check
    src=[set(V[x]) for x in e['end']]
    if sign: src=[set(range(10))-s for s in src]
    img={frozenset(p[i] for i in s) for s in src}
    ok=img=={frozenset(V[x]) for x in reps[j]} and sorted(p)==list(range(10))
    bad+=not ok; out.append({'end':e['end'],'class':j,'perm':p,'sign':sign})
json.dump(out,open('certwalk.json','w'))
print('certificates',len(out),'failed',bad)
