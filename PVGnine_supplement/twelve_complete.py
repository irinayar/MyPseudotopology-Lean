# python twelve_complete.py 14, after twelve_all.py
# the logs that contain solutions: is every such log complete (last event closes the first node) and free of other errors?
import sys,time,pickle,numpy as np; from multiprocessing import Pool; import twelve as tw
A=np.load('twelve_roots.npy'); I0=tw.Checker.__init__; F0=tw.Checker.flush; LAST=[None]
def init(s,*a,**k): I0(s,*a,**k); LAST[0]=s
tw.Checker.__init__=init
def f(z):
    a=tw.job(z); K=LAST[0]; s=[x[1] for x in K.err if x[0]=='solution']; q=[x[1] for x in K.err if x[0]=='open']; bad=[x for x in K.err if x[0] not in('solution','open')]
    return z[0],a[1],K.done and len(K.st)==1,not bad and s==q and len(s)==a[1],a[3],K.n,tuple(z[2][0]) if len(z)>2 else (),s
if __name__=='__main__':
    t0=time.time(); J=[]; R=[]
    for i in (583,541): a=tw.job((i,A[i],None,2)); assert a[2] and a[1]==0; J+=[(i,A[i],s) for s in a[8]]
    print('parts',len(J),flush=True)
    with Pool(int(sys.argv[1])) as p:
        for a in p.imap_unordered(f,J):
            R.append(a)
            if len(R)%200==0: print(len(R),'%.0f s'%(time.time()-t0),flush=True)
    Q=[a for a in R if a[1]>0]; print('parts',len(R),'complete logs',sum(a[2] for a in R),'no other error',sum(a[3] for a in R),'with solutions',len(Q),'solutions',sum(a[1] for a in Q),'exclusions',sum(a[4] for a in R),'%.0f s'%(time.time()-t0))
    S={}; 
    for a in R: S.setdefault(a[0],[]).extend(a[7])
    old=pickle.load(open('twelve_all.pkl','rb'))[1]; print('the same solutions as before',{i:sorted(map(tuple,S[i]))==sorted(map(tuple,old[i])) for i in S})
