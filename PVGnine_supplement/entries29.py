"on every structure found: items (iv), (v) and the list of entries, from the whole matrix; and an independent invariant to see that the structures are different"
import json,itertools,sys
from collections import Counter
from check29 import expand
g=json.load(open(sys.argv[1]))['structures']; bad=0; inv=set(); ne=Counter()
for o in g:
    d=o[0]; C=expand(o); part=[0 if (C[0][j]%4==1) else 1 for j in range(18)]; e=0; neg=[[C[i][j] in(-3,-5) for j in range(18)] for i in range(18)]
    for i in range(18):
        for j in range(i):
            v=C[i][j]; bad+=v not in((-3,1,5) if part[i]==part[j] else (-5,-1,3))
            if part[i]!=part[j]: e+=(v+1)//4
    bad+=-16*e<81-d*d
    bad+=any(neg[i][j] and neg[i][k] and neg[j][k] and len({part[i],part[j],part[k]})>1 for i,j,k in itertools.combinations(range(18),3))
    k=[tuple(sorted(r)) for r in C]
    for _ in range(3): k=[hash((k[i],tuple(sorted((C[i][j],k[j]) for j in range(18) if j!=i)))) for i in range(18)]
    inv.add(tuple(sorted(k)))
print(len(g),'structures, violations',bad,', at least',len(inv),'different up to permutations of the sites')
