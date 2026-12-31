"""five splits with two classes: linear program for the classes of the other five splits (at least two, at most seven in each, weights 0<=v<=8-stuff/10 and v<=1/(x R^+ x))"""
import numpy as np,time,sys,pickle
from filt8 import *
from collections import Counter
def five(a):
    q,(s,i,j,m)=a; X=X8(q); R=M-7.5*X.T@X; e,V=np.linalg.eigh(R); k=e>1e-7; out=(abs(C@V[:,~k])<1e-6).all(1); t=((C@V[:,k])**2/e[k]).sum(1)
    lo=10*W(C@z.T).sum(1)+15*W(C@X.T).sum(1)+14*W(C@C[i])+14*W(C@C[j]); ub=np.minimum(8-lo/20,1/t); ok=out&(ub>1e-9); ok[s*924:s*924+924]=False; c=np.flatnonzero(ok)
    A=np.c_[RC[:,[i,j]],RC[:,c]]; b=np.r_[R[iu]]; o=np.r_[0,0,1/ub[c]]; r=linprog(o,A_eq=A,b_eq=b,bounds=[(7,8)]*2+[(0,u) for u in ub[c]],method='highs'); return r.status,(r.fun if r.status==0 else -1),len(c),(r.x[:2] if r.status==0 else None),(np.sort(r.x[2:][r.x[2:]>1e-7]) if r.status==0 else None)
if __name__=='__main__':
    t0=time.time(); D=pickle.load(open('fifth.pkl','rb')); T=[(q,l) for q,L in D for l in L]; n=int(sys.argv[1]) if len(sys.argv)>1 else len(T); I=np.random.default_rng(0).permutation(len(T))[:n]
    with ProcessPoolExecutor(6) as ex: r=list(ex.map(five,[T[i] for i in I],chunksize=5))
    pickle.dump([(T[i],x) for i,x in zip(I,r)],open("lpfive.pkl","wb"))
