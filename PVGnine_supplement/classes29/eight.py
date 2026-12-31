"""The eight classes x=(a^k,y), k=1..4, two for every k, in the case of the last matrix.  y balanced on B (12 sites, triples 0-2,3-5,6-8,9-11).
v+v'=15 and 10v=80-stuff, stuff=5m+sum W v (W=((x.x')^2-4)/32) => every pair has stuff 10, v,v' in [7,8].
So: inside a pair x.x'=+-2; a pair with m_1+m_2=:m has m<=2, and an edge (|x.x'|=6) to another pair costs >=7, at most one end per pair and then m=0."""
import numpy as np,itertools,time,json,sys
t0=time.time()
Y=np.array([[1 if i in c else -1 for i in range(12)] for c in itertools.combinations(range(12),6)],dtype=np.int64); n=len(Y); bits=((Y<0)@(1<<np.arange(12))); idx={int(b):i for i,b in enumerate(bits)}
G=Y@Y.T; m=(abs(Y.reshape(n,4,3).sum(2))==3).sum(1); CR=((2+G)**2-4)//32; IN=((6+G)**2-4)//32
P=np.array([(i,j) for i in range(n) for j in range(i+1,n) if IN[i,j]==0 and m[i]+m[j]<=2]); pm=m[P].sum(1); print('pairs',len(P),np.bincount(pm))
gens=[]
def perm(p): return np.array([idx[int(b)] for b in ((Y[:,p]<0)@(1<<np.arange(12)))])
base=list(range(12))
for p in ([1,0]+base[2:],[1,2,0]+base[3:],[3,4,5,0,1,2]+base[6:],[3,4,5,6,7,8,9,10,11,0,1,2]): gens.append(perm(p))
key={(int(a),int(b)):q for q,(a,b) in enumerate(P)}; seen=np.full(len(P),-1); reps=[]
def img(g,q): a,b=g[P[q,0]],g[P[q,1]]; return key[(min(a,b),max(a,b))]
for q in range(len(P)):
    if seen[q]>=0: continue
    st=[q]; seen[q]=len(reps); 
    while st:
        r=st.pop()
        for g in gens:
            s=img(g,r)
            if seen[s]<0: seen[s]=len(reps); st.append(s)
    reps.append(q)
print('orbits of pairs',len(reps),'%.0f s'%(time.time()-t0),flush=True)
import ctypes
from concurrent.futures import ThreadPoolExecutor
lib=ctypes.CDLL('./eight.dll'); lib.eight.restype=ctypes.c_longlong
colsum=Y[P[:,0]]+Y[P[:,1]]; col=(((colsum+2)//2).astype(np.uint64)<<(4*np.arange(12,dtype=np.uint64))).sum(1).astype(np.uint64); order=np.argsort(col,kind='stable').astype(np.int32)
T=np.empty((n,len(P)),np.uint8)
for y in range(n): T[y]=np.minimum(CR[y][P].sum(1),50)
pa,pb=P[:,0].astype(np.int32),P[:,1].astype(np.int32); p8=pm.astype(np.uint8); v=lambda a:a.ctypes.data_as(ctypes.c_void_p); TH=13; sol=[]
for o,q in enumerate(reps):
    e=T[pa[q]].astype(int)+T[pb[q]]; L=np.flatnonzero((seen>=o)&((e==0)|((e==1)&(pm==0)&(pm[q]==0)))).astype(np.int32)
    def f(s):
        cap=3000000; out=np.empty((cap,3),np.int32); st=np.zeros(3,np.int64); k=lib.eight(len(P),v(pa),v(pb),v(p8),v(col),v(T),v(order),int(q),v(L),len(L),s,TH,v(out),ctypes.c_longlong(cap),v(st),v(np.zeros(len(P),np.uint8)),v(np.zeros(len(P),np.uint8))); assert k<=cap; return out[:k].copy(),st
    with ThreadPoolExecutor(TH) as ex: R=list(ex.map(f,range(TH)))
    a=np.concatenate([r[0] for r in R]); sol.append(np.c_[np.full(len(a),q),a]); print(o,'orbit',int((seen==o).sum()),'pm',pm[q],'L',len(L),'stat',sum(r[1] for r in R).tolist(),'solutions',len(a),'%.0f s'%(time.time()-t0),flush=True)
sol=np.concatenate(sol); np.savez('eight.npz',sol=sol,P=P,bits=bits); print('solutions',len(sol))
