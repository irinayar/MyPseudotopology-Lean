"""second enumeration: random numbering of the pairs, orbits of the first pair in another order, exact integers; compares the types with those of eight.py+psd8.py+orb8.py"""
import ctypes,numpy as np,itertools,time,sys
from concurrent.futures import ThreadPoolExecutor
t0=time.time(); lib=ctypes.CDLL('./again8.dll'); lib.run.restype=ctypes.c_longlong; v=lambda a:a.ctypes.data_as(ctypes.c_void_p)
# self-test of the exact test against floating point
rng=np.random.default_rng(11); half=[sum(1<<i for i in c) for c in itertools.combinations(range(12),6)]
def H(c):
    y=1-2*((np.array(c)[:,None]>>np.arange(12))&1); f=y.reshape(8,4,3).sum(2); s=np.repeat(range(4),2); return 144*np.eye(8)-6*(np.where(s[:,None]==s[None],6,2)+y@y.T)-f@f.T
Z=np.load('eight.npz'); P0,b0=Z['P'],Z['bits']; g=np.load('psd8.npz')['good']; bad=0; cnt=[0,0]
for i in range(20000):
    c=b0[P0[g[rng.integers(len(g))]]].reshape(-1) if i%2 else b0[P0[Z['sol'][0:1][0] if i==0 else rng.integers(0,len(P0),4)]].reshape(-1); c=np.array(c,dtype=np.uint16)
    if i%4==1: c[rng.integers(8)]=half[rng.integers(924)]
    e=np.linalg.eigvalsh(H(c))[0]; r=lib.psd(v(c)); cnt[r]+=1; bad+=(r!=int(e>-1e-7))
print('exact test against floating point: differences',bad,'values',cnt,flush=True)
prs=[(a,b) for a,b in itertools.combinations(half,2) if (12-2*bin(a^b).count('1')) in (-4,-8)]; mo=lambda a:sum(((a>>3*t)&7) in (0,7) for t in range(4)); prs=[p for p in prs if mo(p[0])+mo(p[1])<=2]
prs=[prs[i] for i in rng.permutation(len(prs))]; n=len(prs); A=np.array([p[0] for p in prs],np.uint16); B=np.array([p[1] for p in prs],np.uint16); num={frozenset(p):i for i,p in enumerate(prs)}
first=np.full(1<<18,-1,np.int32); nxt=np.full(n,-1,np.int32); key=((A&B).astype(np.uint64)|((A^B).astype(np.uint64)<<np.uint64(12))); h=((key*np.uint64(11400714819323198485))>>np.uint64(46)).astype(int)
for i in range(n): nxt[i]=first[h[i]]; first[h[i]]=i
# orbits of the pairs under S3 wr S4 by union-find on generators
par=list(range(n))
def fd(x):
    while par[x]!=x: par[x]=par[par[x]]; x=par[x]
    return x
def pm(m,p): return sum(((m>>p[i])&1)<<i for i in range(12))
I=list(range(12))
for p in ([1,0]+I[2:],[0,2,1]+I[3:],[3,4,5,0,1,2]+I[6:],I[:3]+[6,7,8,3,4,5]+I[9:],I[:6]+[9,10,11,6,7,8]):
    im={m:pm(m,p) for m in half}
    for i,(a,b) in enumerate(prs): par[fd(i)]=fd(num[frozenset((im[a],im[b]))])
R=np.array([fd(i) for i in range(n)]); O=sorted(set(R.tolist()),key=lambda r:(int((R==r).sum()),r)); print('pairs',n,'orbits',len(O),'%.0f s'%(time.time()-t0),flush=True)
okk=np.ones(n,np.int32); res=[]; tot=0; DEP=0; TH=int(sys.argv[1])
for r in O:
    q=int(np.flatnonzero(R==r)[-1])
    def f(s):
        cap=200000; out=np.empty((cap,4),np.int32); al=np.zeros(2,np.int64); L=np.empty(n,np.int32); k=lib.run(n,v(A),v(B),v(okk),v(first),v(nxt),q,s,TH,v(L),v(out),ctypes.c_longlong(cap),v(al)); assert k<=cap; return out[:k].copy(),int(al[0]),int(al[1])
    with ThreadPoolExecutor(TH) as ex: w=list(ex.map(f,range(TH)))
    res+=[x[0] for x in w]; tot+=sum(x[1] for x in w); DEP+=sum(x[2] for x in w); okk[R==r]=0 
    print(len(res)//TH,int((R==r).sum()),sum(len(x[0]) for x in w),sum(x[1] for x in w),'%.0f s'%(time.time()-t0),flush=True)
res=np.concatenate(res); print('sets that pass',len(res),'of',tot,'sets with dependent differences',DEP); np.save('again8.npy',np.stack([A[res],B[res]],2))
