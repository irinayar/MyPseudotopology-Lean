# n=16, s=25: for each of the three matrices K: is there a pair of balanced x,y with x.y=-4 and K(x-y)=0 ? (integers only)
import numpy as np, itertools
from lat0 import K
X=np.array([[1 if i in c else -1 for i in range(16)] for c in itertools.combinations(range(16),8)],dtype=np.int64)
import collections
for dd in range(3):
    k=K(dd); Y=X@k; g=collections.defaultdict(list)
    for i,r in enumerate(map(bytes,Y)): g[r].append(i)      # K(x-y)=0 iff Kx=Ky
    cnt=collections.Counter()
    for L in g.values():
        G=X[L]@X[L].T; iu=np.triu_indices(len(L),1); cnt.update(G[iu].tolist())
    print('K with',dd,'double edges: groups',len(g),'products of pairs with Kx=Ky:',sorted(cnt.items()))
print('Q entries times 300: diagonal',15*20*0+3*16-4,' product 0:',-16,' product -4:',-(15*-4+16),'; four pairwise orthogonal: ',4*(44-3*16))
