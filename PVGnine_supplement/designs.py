"""All sets of nine pairs of balanced classes on ten rows (products +-6 in a pair, +-2 otherwise, all 45 row products -2) that contain a given pair.
Writes designs.npy for tenpat.py.  Needs designs.dll or designs.so, see designs.c."""
import ctypes,itertools,os,time,sys,pickle
import numpy as np
from multiprocessing import Pool
V=np.array([[1 if (i==0 or i in s) else -1 for i in range(10)] for s in map(set,itertools.combinations(range(1,10),4))]); D=abs(V@V.T); iu=np.triu_indices(10,1); Q=V[:,iu[0]]*V[:,iu[1]]
P=[(i,j) for i in range(126) for j in range(i+1,126) if D[i,j]==6]; n=len(P)
ps=np.zeros((n,48),np.int8); ps[:,:45]=[Q[i]+Q[j] for i,j in P]
a=np.array(P); ok=np.ones((n,n),bool)
for x in (0,1):
    for y in (0,1): ok&=D[np.ix_(a[:,x],a[:,y])]==2
adj=np.zeros((n,25),np.uint64)
for i in range(n):
    for j in np.nonzero(ok[i])[0]: adj[i,j>>6]|=np.uint64(1)<<np.uint64(j&63)
li=ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'designs.dll' if os.name=='nt' else 'designs.so')); li.count.restype=ctypes.c_uint64
C2=[int(j) for j in np.nonzero(ok[0])[0]]
def job(t):
    g=C2[t]; c=adj[0]&adj[g]; c=c.copy()
    for h in C2[:t]: c[h>>6]&=~(np.uint64(1)<<np.uint64(h&63))
    o=np.zeros((200000,9),np.int32); nn=ctypes.c_uint64(); p=lambda x:x.ctypes.data_as(ctypes.c_void_p)
    f=li.count(n,p(ps),p(adj),0,g,p(c),p(o),200000,ctypes.byref(nn)); return t,f,nn.value,o[:min(f,200000)].copy()
if __name__=='__main__':
    print('items',n,'compatible with the first',len(C2),flush=True); t0=time.time(); tot=0; nd=0; R=[]
    with Pool(14) as p:
        for i,(t,f,m,o) in enumerate(p.imap(job,range(len(C2)))):
            tot+=f; nd+=m; R.append(o)
            if i%60==0: print(i,tot,nd,round(time.time()-t0,1),flush=True)
    print('solutions with the first pair',tot,'nodes',nd,round(time.time()-t0,1)); np.save('designs.npy',np.concatenate(R))
