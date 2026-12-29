"""On the list of matrices for 29 classes, with integers:
(1) how many are different up to permutations of the sites (exact search for a permutation, not only an invariant);
(2) for how many of them some balanced class y has x.y = +-2 for all other classes, that is y^T C y = 436. Only such a class can have the probability 4/85."""
import json,sys,itertools
from collections import defaultdict
import numpy as np
from check29 import expand
g=json.load(open(sys.argv[1]))['structures']; M=[expand(o) for o in g]
def colours(C):
    k=[tuple(sorted(r)) for r in C]
    for _ in range(4): k=[(k[i],tuple(sorted((C[i][j],k[j]) for j in range(18) if j!=i))) for i in range(18)]; k=[hash(a) for a in k]
    return k
def permutation(C,D,c,d):
    "p with D[p[i]][p[j]]=C[i][j], or None; the colours c,d only shorten the search"
    o=sorted(range(18),key=lambda i:(c.count(c[i]),c[i])); p={}
    def go(n):
        if n==18: return True
        i=o[n]
        for v in range(18):
            if v not in p.values() and d[v]==c[i] and all(D[v][p[j]]==C[i][j] for j in o[:n]):
                p[i]=v
                if go(n+1): return True
                del p[i]
        return False
    return p if go(0) else None
import random; random.seed(1)
for n in random.sample(range(len(M)),300):                                       # control: a shuffled copy must be recognised
    q=random.sample(range(18),18); D=[[M[n][q[i]][q[j]] for j in range(18)] for i in range(18)]; assert permutation(M[n],D,colours(M[n]),colours(D))
print('control: 300 shuffled copies recognised')
G=defaultdict(list); K=[colours(C) for C in M]
for n,k in enumerate(K): G[tuple(sorted(k))].append(n)
diff=0; pairs=0
for L in G.values():
    reps=[]
    for n in L:
        for r in reps:
            p=permutation(M[n],M[r],K[n],K[r])
            if p: assert all(M[r][p[i]][p[j]]==M[n][i][j] for i in range(18) for j in range(18)); pairs+=1; break
        else: reps.append(n)
    diff+=len(reps)
print(len(M),'matrices,',len(G),'values of the invariant,',diff,'different up to permutations;',pairs,'repeated')
Y=np.array([[1 if (i==0 or i in s) else -1 for i in range(18)] for s in map(set,itertools.combinations(range(1,18),8))]); iu=np.triu_indices(18,1)
F=(Y[:,iu[0]]*Y[:,iu[1]]).astype(np.float32); low=[]; zeros=0                    # all numbers are integers below 2^24, so float32 is exact
A=np.array([np.array(C)[iu] for C in M],dtype=np.float32)
for s in range(0,len(A),200):
    t=(F@A[s:s+200].T*2+522-436).astype(np.int64); assert (t%32==0).all(); t//=32; low+=list(t.min(0)); zeros+=int((t==0).sum())
low=np.array(low); print('smallest t:',{int(v):int((low==v).sum()) for v in sorted(set(low))},'; classes with t=0:',zeros,'; t<0 occurs:',bool((low<0).any()))
