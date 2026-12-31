"""canonical form of the sets of eight classes under the permutations of the splits, of the triples and inside the triples"""
import numpy as np,itertools,time,json,sys
from collections import Counter
t0=time.time(); Z=np.load('eight.npz'); P,bits=Z['P'],Z['bits']; g=np.load('psd8.npz')['good']
def canon(s):
    b=bits[P[s].reshape(len(s),8)]; best=None
    col=np.stack([((b>>l)&1) for l in range(12)],2) # N x 8 x 12
    for p in itertools.permutations(range(4)):
        for sw in itertools.product((0,1),repeat=4):
            r=[2*p[k]+(sw[k]^e) for k in range(4) for e in (0,1)]; c=(col[:,r]*(1<<np.arange(8))[None,:,None]).sum(1).reshape(-1,4,3); c=np.sort(c,2); t=(c[:,:,0]<<16)|(c[:,:,1]<<8)|c[:,:,2]; t=np.sort(t,1).astype(np.uint64)
            h=(t[:,0]<<np.uint64(40))|(t[:,1]<<np.uint64(16))|(t[:,2]>>np.uint64(8)); l=((t[:,2]&np.uint64(255))<<np.uint64(24))|t[:,3]
            if best is None: best=(h,l)
            else: m=(h<best[0])|((h==best[0])&(l<best[1])); best=(np.where(m,h,best[0]),np.where(m,l,best[1]))
    return best
if __name__=='__main__':
    H=[];L=[]
    for i in range(0,len(g),40000): h,l=canon(g[i:i+40000]); H.append(h); L.append(l)
    K=np.stack([np.concatenate(H),np.concatenate(L)],1); u,ix,c=np.unique(K,axis=0,return_index=True,return_counts=True); print('orbits',len(u),'%.0f s'%(time.time()-t0)); np.savez('orb8.npz',key=u,sol=g[ix],count=c)
