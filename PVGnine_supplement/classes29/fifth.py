"""a fifth split with exactly two classes x,x' (v+v'=15, 7<=v<=8): all possibilities, with the interval of v for which the rest is positive semidefinite"""
import numpy as np,time,sys,pickle
from filt8 import *
from collections import Counter
def best(R,x,y):
    # g(v)=smallest eigenvalue of R-v xx^T-(15-v) yy^T is concave in v
    g=lambda v: np.linalg.eigvalsh(R-v*np.outer(x,x)-(15-v)*np.outer(y,y))[0]
    a,b=7.,8.; ga,gb=g(a),g(b); gm=g(7.5); m=max(ga,gb,gm)
    if m>-1e-6: return m
    p=(5**.5-1)/2; c,d=b-p*(b-a),a+p*(b-a); gc,gd=g(c),g(d)
    for _ in range(40):
        if gc>gd: b,d,gd=d,c,gc; c=b-p*(b-a); gc=g(c)
        else: a,c,gc=c,d,gd; d=a+p*(b-a); gd=g(d)
        m=max(m,gc,gd)
        if m>-1e-6: break
    return m
def one(q):
    X=X8(q); R=M-7.5*X.T@X; e,V=np.linalg.eigh(R); k=e>1e-7; out=(abs(C@V[:,~k])<1e-6).all(1); t=((C@V[:,k])**2/e[k]).sum(1); lo=(10*W(C@z.T).sum(1)+15*W(C@X.T).sum(1)); ok=out&(lo<=20)&(t<=1/7+1e-7)
    n0=ok.reshape(6,924).sum(1); L=[]; near=[]
    for s in range(6):
        c=s*924+np.flatnonzero(ok[s*924:s*924+924])
        for i in range(len(c)):
            for j in range(i):
                x,y=C[c[i]],C[c[j]]
                if abs(x@y)!=2: continue
                m=best(R,x,y); near.append(m)
                if m>-1e-6: L.append((s,int(c[i]),int(c[j]),m))
    return n0,L,np.histogram(near,[-1e9,-10,-1,-1e-1,-1e-2,-1e-4,-1e-6,1e9])[0]
if __name__=='__main__':
    t0=time.time(); s=np.load('filt8.npy')
    with ProcessPoolExecutor(12) as ex: r=list(ex.map(one,s,chunksize=20))
    print('types',len(s),'candidates',sum(x[0].sum() for x in r),'eigenvalue histogram',sum(x[2] for x in r),'%.0f s'%(time.time()-t0)); print('types with a fifth pair',sum(len(x[1])>0 for x in r),'fifth pairs',sum(len(x[1]) for x in r)); pickle.dump([(q,x[1]) for q,x in zip(s,r) if x[1]],open('fifth.pkl','wb'))
