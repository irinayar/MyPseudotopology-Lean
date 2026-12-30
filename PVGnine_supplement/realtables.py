"""Which of the 4888 tables of sixgroups.py belong to six patterns?  For the six used patterns with x_i=x_j=1 write a 6 x 16 matrix with
the entry 1 where the pattern has the value -1 at one of the other 16 sites.  A table u (x.y = 4u-2) belongs to six balanced patterns if
there is such a matrix with row sums 9 and u+4 common ones in the rows x,y.  There is no zero column, because
P(X_i=X_j=X_l=1) <= 35/170 < 40/170.  realtables.c counts the matrices up to permutations of the 16 columns (integers only).
Second method: the numbers of columns of the 63 types solve a system of linear equations; HiGHS decides if there is an integer solution.
usage: realtables.py [processes]     compile realtables.c first"""
import os,sys; os.environ['OPENBLAS_NUM_THREADS']='1'
import time,ctypes
import numpy as np
from multiprocessing import Pool
from scipy.optimize import milp,LinearConstraint,Bounds
I=np.triu_indices(6,1); BIT=np.array([[t>>x&1 for t in range(1,64)] for x in range(6)]); D=None
A=np.r_[np.ones((1,63)),BIT,[BIT[x]*BIT[y] for x,y in zip(*I)]]
def one(t):
    global D
    if D is None: D=ctypes.CDLL(os.path.abspath('realtables.'+('dll' if os.name=='nt' else 'so'))); D.run.restype=ctypes.c_longlong; D.run.argtypes=[ctypes.c_void_p,ctypes.c_void_p,ctypes.c_longlong]
    U=np.zeros((6,6),np.int32); U[I]=t; U=(U+U.T+4).astype(np.int32); n=D.run(U.ctypes.data,None,0)
    b=np.r_[16,[9]*6,np.array(t)+4]; q=milp(np.zeros(63),constraints=LinearConstraint(A,b,b),integrality=np.ones(63),bounds=Bounds(0,16))
    ok=q.status==0
    if ok: assert (A.astype(int)@np.rint(q.x).astype(int)==b).all()
    else: assert q.status==2
    return n,ok
if __name__=='__main__':
    t0=time.time(); L=[tuple(map(int,l.split())) for l in open('grouptables.txt') if l[0] in '-0123456789']
    with Pool(int(sys.argv[1]) if len(sys.argv)>1 else 4) as p: r=p.map(one,L,chunksize=8)
    n=[a for a,b in r]; print('tables',len(L)); print('tables of six patterns: %d by counting, %d by integer programming, the same tables: %s'%(sum(a>0 for a in n),sum(b for a,b in r),all((a>0)==b for a,b in r)))
    print('tables of no six patterns:',sum(a==0 for a in n)); print('matrices up to permutations of the 16 columns: %d, at most %d for one table'%(sum(n),max(n))); print('seconds %.0f'%(time.time()-t0))
