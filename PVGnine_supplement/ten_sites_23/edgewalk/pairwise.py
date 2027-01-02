# Pairwise test of the 11 vertex supports with 18 patterns (T18.json: the six of the random search,
# T18new.json: the five new ones from the edge walk) up to permutations of the 10 sites and the change of all signs,
# with the exact test iso() of classify.py, and the simple invariant that separates them: for each t, the number of
# triples of sites contained in exactly t of the 18 positive 5-sets (the change of all signs turns t into 3-t).
import sys,json; sys.path.insert(0,'.')
from classify import masks,comp,iso,invariant
from collections import Counter
T=[masks(t) for t in json.load(open('T18.json'))]+[masks(t) for t in json.load(open('T18new.json'))]
eq=lambda a,b: iso(a,b) or iso(comp(a),b)
print([[int(eq(a,b)) for b in T] for a in T])
print('self-complementary up to perm:',[int(iso(comp(a),a)) for a in T])
for k in range(11):
    c=Counter(invariant(T[k])[2]); print(k,[c.get(t,0) for t in range(4)])
