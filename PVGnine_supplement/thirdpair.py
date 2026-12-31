"""The types that certify29.py leaves open: a law has at least three pairs of sites with C=-5, so there is a further pair l,m.  All of them are tried."""
import sys,pickle,time,numpy as np; from collections import Counter; from multiprocessing import Pool
from pairsearch import BASE,search; from certify29 import cands; from types29 import types
def f(a):
    j,t,l,m=a; A=np.array(t,dtype=np.int64); K,kw=A[:,1:],A[:,0]; R=BASE-(K.T*kw)@K; Rp=np.linalg.pinv(R.astype(float),rcond=1e-9,hermitian=True); return (j,l,m)+search(K,kw,R,Rp,cands(K,kw),l,m)
if __name__=='__main__':
    T=pickle.load(open('types2.pkl','rb')); bad=pickle.load(open('cert2.pkl','rb'))[1]; J=[]; t0=time.time()
    for j in bad:
        A=np.array(T[j]); K,kw=A[:,1:],A[:,0]; q=[(b,a) for a in range(18) for b in range(a) if (K[:,a]==K[:,b]).sum()==12 and kw[K[:,a]==K[:,b]].sum()==160]
        assert len(K)==14 and len(q)==2; J+=[(j,T[j],b,a) for a in range(18) for b in range(a) if (b,a) not in q]      # the two pairs of the first two steps
    with Pool(int(sys.argv[1])) as p: r=sorted(p.imap_unordered(f,J),key=lambda x:x[:3])
    L=[(np.vstack([np.array(T[j])[:,1:],Y]).tolist(),np.array(T[j])[:,0].tolist()+w.tolist()) for j,l,m,n,s in r for Y,w in s]; N=types(L,int(sys.argv[1]))
    print('types',len(bad),'tests',len(r),'nodes',sum(x[3] for x in r),'completions',len(L),'types',len(N),'patterns',Counter(len(t) for t in N),'%.0f s'%(time.time()-t0)); pickle.dump(r,open('third.pkl','wb')); pickle.dump(sorted(N),open('types3.pkl','wb'))
