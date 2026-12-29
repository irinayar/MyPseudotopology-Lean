"""Laws with exactly 29 patterns: the conditions on the sums d_i of the bits, for the matrices in the list matrices29_d6.json.
(a) all counts of ordered pairs (29+a d_i+b d_j+ab C_ij)/4 are integers and at least 6;
(b) 62(8C-180I+10J)-64 d d^T is positive semidefinite (every rejection is confirmed with integers);
(c) the test with the patterns of probability below 5/170 (rounded numbers)."""
import itertools,json,sys
import numpy as np
from multiprocessing import Pool
from check29 import expand
J=np.ones((18,18)); I=np.eye(18)
CL=np.array([[1 if i in s else -1 for i in range(18)] for s in itertools.combinations(range(18),9) if 0 in s])        # 24310 classes
def job(C):
    C=np.array(C); par=(C[0]%4==1); par[0]=True; A,B=(np.nonzero(par)[0],np.nonzero(~par)[0])
    if len(A)<len(B): A,B=B,A
    assert (len(A),len(B))==(15,3); L=[]
    for r in range(4):
        for b in itertools.combinations(B,r):
            for a in itertools.combinations(A,r+3):
                d=np.zeros(18,int); d[A]=1; d[B]=-1; d[list(b)]=3; d[list(a)]=-3; L.append(d)
    D=np.array(L); assert (D.sum(1)==0).all(); ok=np.ones(len(D),bool)
    for i in range(18):
        for j in range(i):
            c=C[i,j]; ok&=(29+c>=24+abs(D[:,i]+D[:,j]))&(29-c>=24+abs(D[:,i]-D[:,j]))
    D=D[ok]; n1=len(D); keep=[]
    for d in D:
        M=62*(8*C-180*np.eye(18,dtype=int)+10)-64*np.outer(d,d); l,v=np.linalg.eigh(M.astype(float))
        if l[0]<-1e-6:
            if any(int(u@M@u)<0 for u in (np.rint(v[:,0]*f).astype(np.int64) for f in (30,1000,100000))): continue
        keep.append(d)
    n2=len(keep); n3=0
    if n2:                                                                   # triples x_i=x_j!=x_k that occur in only six classes
        bad=np.zeros(len(CL),bool)
        for k in range(18):
            for i,j in itertools.combinations([q for q in range(18) if q!=k],2):
                if 29+C[i,j]-C[i,k]-C[j,k]==24: bad|=(CL[:,i]==CL[:,j])&(CL[:,i]!=CL[:,k])
        X0=CL[~bad]
    for d in keep:
        Y=np.c_[np.ones(2*len(X0)),np.r_[X0,-X0]]; use=np.ones(len(Y),bool)
        for i in range(18):
            for j in range(18):
                if i!=j and 29+d[i]-d[j]-C[i,j]==24: use&=~((Y[:,i+1]==1)&(Y[:,j+1]==-1))
        Y=Y[use]; R=np.block([[np.array([[29.]]),d[None]*1.],[d[:,None]*1.,C*1.]]); K=8*R; K[0,0]-=170; K[1:,1:]-=180*I-10*J
        l,v=np.linalg.eigh(K); Z=Y@v; pos=l>1e-7; inv=(Z[:,pos]**2/l[pos]).sum(1); out=(Z[:,~pos]**2).sum(1)>1e-9; q=np.where(out,0,np.minimum(8,1/np.maximum(inv,1e-9))); h=np.maximum(0,q-3)
        M=3*R-K+(Y*h[:,None]).T@Y
        if np.linalg.eigvalsh(M)[0]>-1e-6: n3+=1
    return n1,n2,n3
if __name__=='__main__':
    L=[expand(o) for o in json.load(open(sys.argv[1]))['structures']]; L=L[::int(sys.argv[3]) if len(sys.argv)>3 else 1]
    with Pool(int(sys.argv[2])) as P: R=np.array(P.map(job,L,chunksize=20))
    print('matrices',len(L)); [print(t,'choices of d:',int(R[:,i].sum()),'matrices with a choice:',int((R[:,i]>0).sum())) for i,t in enumerate(('(a)','(b)','(c)'))]
