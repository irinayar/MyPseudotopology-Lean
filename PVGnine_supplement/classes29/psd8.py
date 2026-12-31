"""condition 144 I-(6 X X^T+F F^T)>=0 (all v=15/2), for all sets of eight.py; the sets whose four differences y-y' are linearly dependent are kept apart (there v=15/2+-delta is possible)"""
import numpy as np,time,itertools
from concurrent.futures import ProcessPoolExecutor
Z=np.load('eight.npz'); P,bits=Z['P'],Z['bits']; Y=(1-2*((bits[:,None]>>np.arange(12))&1)).astype(np.int32); F=Y.reshape(-1,4,3).sum(2); GB=Y@Y.T; FF=F@F.T
A=np.array([[1,1]+[1 if j==k else -1 for j in range(4)] for k in range(4)]); GA=np.repeat(np.repeat(A@A.T,2,0),2,1)
def f(j):
    s=np.load('sol.npy',mmap_mode='r')[j*200000:(j+1)*200000]; I=P[s].reshape(len(s),8); g=GB[I[:,:,None],I[:,None,:]]; H=144*np.eye(8)-6*(GA+g)-FF[I[:,:,None],I[:,None,:]]
    D=np.array([[1,-1,0,0,0,0,0,0],[0,0,1,-1,0,0,0,0],[0,0,0,0,1,-1,0,0],[0,0,0,0,0,0,1,-1]]); dep=np.linalg.eigvalsh((D@g@D.T).astype(float))[:,0]<1e-6
    e=np.linalg.eigvalsh(H)[:,0]; return s[(e>-1e-6)&~dep].copy(),s[dep].copy(),np.histogram(e,[-1e9,-50,-20,-5,-1,-1e-6,1e-6,1e9])[0]
if __name__=='__main__':
    t0=time.time(); np.save('sol.npy',Z['sol']); n=len(Z['sol']); K=(n+199999)//200000; a=[];b=[];h=0
    with ProcessPoolExecutor(8) as ex:
        for x,y,z in ex.map(f,range(K)): a.append(x); b.append(y); h=h+z
    a=np.concatenate(a); b=np.concatenate(b); np.savez('psd8.npz',good=a,dep=b); print('sets',n,'smallest eigenvalue histogram',h,'nonnegative, independent differences',len(a),'dependent',len(b),'%.0f s'%(time.time()-t0))
