# n=16, 25 patterns, three matrices K. Second proof without the classes of Step 5.
# The 25 rows: exactly the rows with d_x>0 are orthogonal to N=ker K. Rows not orthogonal to N have p_x=M.
# For Z (d=0) rows only the Gram condition Q_xy=projection is NOT used here; use: sum over Z of (x.h)^2 = 20|h|^2 and
# T=sum d = 25/4, D=sum d xx^T=4K-(7/4)J, G=sum xx^T=20I+4K-3J.
import numpy as np, itertools, collections
from lat0 import K, comp2
X=np.array([[1 if i in c else -1 for i in range(16)] for c in itertools.combinations(range(16),8)],dtype=int)
for dd in range(3):
    k=K(dd); w,v=np.linalg.eigh(k); N=v[:,w<1e-9]; pr=((X@N)**2).sum(1)
    c=collections.Counter(np.round(pr,6)); print('dd',dd,'dim N',N.shape[1],'|P_N x|^2 values',sorted(c.items()))
    print('   need sum over rows =',20*N.shape[1],' so at least',20*N.shape[1]/pr.max(),'rows outside N^perp')
