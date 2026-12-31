# complete search: every matrix; hard ones split below the first two columns; all remaining sets are written down
import sys
import numpy as np,time,pickle
from multiprocessing import Pool
import twelve as tw
A=np.load('twelve_roots.npy'); HARD=(541,546,583)
def f(z):
    t=time.time(); a=tw.job(z); return a+(time.time()-t,len(z)>2 and z[2] is not None)
if __name__=='__main__':
    t0=time.time(); R=[]; o=np.random.default_rng(5).permutation(len(A)); J=[]
    for i in HARD:
        a=tw.job((i,A[i],None,2)); assert a[1]==0 and a[2] and not a[6]; R.append(a+(0,False)); J+=[(i,A[i],s) for s in a[8]]; print(i,'parts',len(a[8]),flush=True)
    J+=[(int(i),A[i]) for i in o if i not in HARD]; print('jobs',len(J),flush=True); sol={}
    with Pool(int(sys.argv[1])) as p:
        for k,a in enumerate(p.imap_unordered(f,J)):
            R.append(a); e=a[6]; s=[x[1] for x in e if x[0]=='solution']; q=[x[1] for x in e if x[0]=='open']; bad=[x for x in e if x[0] not in('solution','open')]
            if bad or s!=q or len(s)!=a[1]: 
                if not(a[1]==-2 and not e): print('PROBLEM',a[0],a[1],a[2],bad[:2],len(s),len(q),flush=True)
            if s: sol.setdefault(a[0],[]).extend(s)
            if (k+1)%500==0: print(k+1,'%.0f s'%(time.time()-t0),{i:len(x) for i,x in sol.items()},flush=True)
    pickle.dump((R,sol),open('twelve_all.pkl','wb')); print('done %.0f s'%(time.time()-t0),{i:len(x) for i,x in sol.items()},'accepted logs',sum(a[2] for a in R),'of',len(R))
