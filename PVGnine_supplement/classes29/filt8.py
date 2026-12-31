"""for every balanced x of 18 signs: 5 sum_z W(x,z)+7.5 sum_8 W(x,x')<=80.  The other programs import the tables of this file."""
import numpy as np,itertools,time,sys
from concurrent.futures import ProcessPoolExecutor
from scipy.optimize import linprog
Z=np.load('eight.npz'); P,bits=Z['P'],Z['bits']; Y=(1-2*((bits[:,None]>>np.arange(12))&1)).astype(np.int32)
U=np.array([[1 if i in c else -1 for i in range(18)] for c in itertools.combinations(range(18),9) if 0 in c],dtype=np.int32); W=lambda g:(g*g-4)//32
z=np.array([[1]*6+[1 if b//3==t else -1 for b in range(12)] for t in range(4)]); cap=2*(80-5*W(U@z.T).sum(1))
A=np.array([[1,1]+[1 if j==k else -1 for j in range(4)] for k in range(4)]); 
def table():
    FA=U[:,:6]@A.T; w=np.lib.format.open_memmap('w8.npy','w+',np.int8,(4,len(U),924))
    for i in range(0,len(U),2000): f=U[i:i+2000,6:]@Y.T; w[:,i:i+2000]=[W(FA[i:i+2000,[k]]+f) for k in range(4)]
    w.flush()
A6=np.array([[1,-1]+[1 if j in c else -1 for j in range(4)] for c in itertools.combinations(range(4),2)]); C=np.array([np.r_[a,y] for a in A6 for y in Y]); iu=np.triu_indices(18); M=180*np.eye(18)-10-5*z.T@z
rows=lambda X: np.array([X[:,i]*X[:,j] for i,j in zip(*iu)]).astype(float)
RC=rows(C); X8=lambda q: np.array([np.r_[A[k],Y[c]] for k in range(4) for c in P[q[k]]])
def pre(L):
    w=np.load('w8.npy',mmap_mode='r'); t=[np.ascontiguousarray(w[k].T) for k in range(4)]
    return [bool((15*sum(t[k][P[q[k]][0]].astype(np.int32)+t[k][P[q[k]][1]] for k in range(4))<=cap).all()) for q in L]
if __name__=='__main__':
    t0=time.time(); s=np.load('orb8.npz')['sol']; ch=[s[i:i+4100] for i in range(0,len(s),4100)]; table()
    with ProcessPoolExecutor(5) as ex:
        k=np.array(sum(ex.map(pre,ch),[])); s=s[k]; print('after the balanced vectors',len(s),'%.0f s'%(time.time()-t0),flush=True); np.save('filt8.npy',s)
