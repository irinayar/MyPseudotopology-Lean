"""Local search: m classes of balanced patterns on 18 sites with weights w >= 0, sum 1; minimise w^T G w - 324/17, G = (x.y)^2.
The value is 0 exactly for a boundary law. Floating point. Arguments: seconds, list of m, number of starts.
Output: m, start, best value, number of finished descents. This search is too weak: with m = 30 it does not find the known law."""
import os; os.environ["OPENBLAS_NUM_THREADS"]="1"
import numpy as np,itertools,sys,time
from multiprocessing import Pool
Y=np.array([[1 if (i==0 or i in c) else -1 for i in range(18)] for c in map(set,itertools.combinations(range(1,18),8))],dtype=float); N=len(Y)
T=324/17
def weights(F):
    "optimal weights >=0 on F by active set; returns value and w"
    G=(Y[F]@Y[F].T)**2; on=np.ones(len(F),bool)
    while True:
        s=np.linalg.lstsq(G[np.ix_(on,on)],np.ones(on.sum()),rcond=None)[0]
        if s.min()>1e-9: break
        k=np.flatnonzero(on); on[k[np.argmin(s)]]=False
    w=np.zeros(len(F)); w[on]=s/s.sum(); return 1/s.sum()-T,w
def run(a):
    m,seed,sec=a; r=np.random.default_rng(seed); t=time.time(); best=(9,None); every=[]
    while time.time()-t<sec:
        F=list(r.choice(N,m,replace=False)); v,w=weights(F); tabu={}; stall=0; b=v; it=0
        while stall<60 and time.time()-t<sec:
            it+=1; D=Y[F].T@(w[:,None]*Y[F]); q=((Y@D)*Y).sum(1)      # gradient: small q is good
            o=np.argsort(w+1e-4*r.random(m))
            i=next((k for k in o if tabu.get(F[k],0)<it),o[0]); out=F[i]
            R=[F[k] for k in range(m) if k!=i]; vr,wr=weights(R); D=Y[R].T@(wr[:,None]*Y[R]); q=((Y@D)*Y).sum(1); q[R]=1e9; q[out]=1e9
            for x,z in list(tabu.items()):
                if z<it: del tabu[x]
                else: q[x]=1e9
            c=np.argpartition(q,12)[:12]; z=[(weights(R+[k])[0],k) for k in c]; v,k=min(z); F=R+[k]; v,w=weights(F); tabu[out]=it+int(r.integers(5,25)); tabu[k]=it+int(r.integers(2,8))
            if v<b-1e-10: b=v; stall=0
            else: stall+=1
            if v<best[0]: best=(v,[int(x) for x in F])
            if v<1e-9: return m,seed,v,best[1],len(every)
        every.append(b)
    return m,seed,best[0],best[1],len(every)
if __name__=="__main__":
    sec=float(sys.argv[1])
    with Pool(8) as p:
        for r in p.imap_unordered(run,[(m,s,sec) for m in map(int,sys.argv[2].split(',')) for s in range(int(sys.argv[3]))]): print(r[0],r[1],'%.6f'%r[2],r[4],flush=True)
