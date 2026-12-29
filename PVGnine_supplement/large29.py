"""For each of the 5298 matrices: the largest number of balanced classes y with y^T C y = 436 and pairwise x.y = +-2.
In a law with this matrix at most so many classes have the probability 4/85.  Integers only."""
import itertools,json,sys
from collections import Counter
import numpy as np
from check29 import expand
M=[expand(o) for o in json.load(open(sys.argv[1]))['structures']]
Y=np.array([[1 if (i==0 or i in s) else -1 for i in range(18)] for s in map(set,itertools.combinations(range(1,18),8))]); iu=np.triu_indices(18,1)
F=(Y[:,iu[0]]*Y[:,iu[1]]).astype(np.float32); A=np.array([np.array(C)[iu] for C in M],dtype=np.float32)       # integers below 2^24, exact in float32
def clique(N):
    best=0
    def go(n,c):
        nonlocal best
        best=max(best,n)
        while c and n+c.bit_count()>best:
            b=c&-c; c^=b; go(n+1,c&N[b.bit_length()-1])
    go(0,(1<<len(N))-1); return best
H=Counter()
for s in range(0,len(A),200):
    t=F@A[s:s+200].T*2+522-436; assert t.min()>=0
    for k in range(t.shape[1]):
        X=Y[t[:,k]==0]; G=abs(X@X.T)==2; H[clique([int(''.join('1' if v else '0' for v in r[::-1]),2) for r in G])]+=1
print(len(M),'matrices; largest number of such classes: number of matrices',dict(sorted(H.items())))
