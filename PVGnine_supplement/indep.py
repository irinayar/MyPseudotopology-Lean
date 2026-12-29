"""A second enumeration of the heavy sets, written separately: no symmetry, no split into big and other classes, classes in the opposite order,
patterns as rows of the class list, and only the counting conditions.  It counts the sets for each number of big classes and compares."""
import os,sys; os.environ["OPENBLAS_NUM_THREADS"]="1"
import json,itertools,collections,time,pickle
import numpy as np
from fractions import Fraction
def classes():
    for c in itertools.combinations(range(1,18),8):
        x=[-1]*18; x[0]=1
        for i in c: x[i]=1
        yield x
ALL=np.array(list(classes()),dtype=np.int64)
def run(C,T=1e9,keep=None):
    C=np.array(C,dtype=np.int64); M=4*C-90*np.eye(18,dtype=np.int64)+5; t0=time.time()
    cap3=np.full(len(ALL),10**6); tab=[]
    for i in range(18):
        for j in range(i+1,18):
            for k in range(j+1,18):
                for a in (1,-1):
                    for b in (1,-1):
                        B2=int(27+a*M[i,j]+b*M[i,k]+a*b*M[j,k]); K=int(28+a*C[i,j]+b*C[i,k]+a*b*C[j,k]); assert K%4==0; tab.append((i,j,k,a,b,B2,K//4))
    memo={}
    for (i,j,k,a,b,B2,K) in tab:
        if B2<16:
            m=(ALL[:,i]*ALL[:,j]==a)&(ALL[:,i]*ALL[:,k]==b); cap3[m]=np.minimum(cap3[m],B2)
    H=np.where(cap3>6)[0][::-1]; big=cap3[H]>10; XH=ALL[H]; n=len(H)
    inn=np.array([[int((XH[:,i]*XH[:,j]==a)[h] and (XH[:,i]*XH[:,k]==b)[h]) for h in range(n)] for (i,j,k,a,b,_,_) in tab]) if n<=12 else np.stack([((XH[:,i]*XH[:,j]==a)&(XH[:,i]*XH[:,k]==b)).astype(int) for (i,j,k,a,b,_,_) in tab])
    B2=np.array([r[5] for r in tab]); K=np.array([r[6] for r in tab]); W=((XH@XH.T)**2-4)//32; np.fill_diagonal(W,0); t=(np.einsum('ij,jk,ik->i',XH,C,XH)-432)//32
    tall=(np.einsum('ij,jk,ik->i',ALL,C,ALL)-432)//32; WA=((ALL@XH.T)**2-4)//32
    delta=18-np.linalg.matrix_rank(C-24.0*np.eye(18),tol=1e-6); lim=np.minimum(B2//6,K); need=B2-6*K; nd=need>0; g=np.where(big,10,4); D3=3*C-2*M
    cnt=collections.Counter(); E=np.stack([np.outer(x,x) for x in XH])
    def psd(F): return np.linalg.eigvalsh(F.astype(float))[0]>-1e-7
    def go(start,Z,c,w):
        # Z: chosen, c: number of chosen classes per pattern, w: sum of W to the chosen ones
        if time.time()-t0>T: raise TimeoutError
        S=E[Z].sum(0) if Z else np.zeros((18,18),np.int64)
        if Z and not (psd(2*M-3*S) and psd(C-S)): return
        zb=[z for z in Z if big[z]]; ok=True
        if (inn[nd][:,Z]@g[Z]<need[nd]).any(): ok=False
        if ok:
            r=sum(int(t[z]-w[z]) for z in Z if not big[z])
            if r<delta:
                q=tall-(WA[:,zb].sum(1) if zb else 0); q[H[zb]]=99; ok=bool((q==0).any())
        if ok:
            cnt['count',len(zb)]+=1
            if psd(D3+(E[Z]*(g[Z]//2)[:,None,None]).sum(0) if Z else D3):
                cnt['eig',len(zb)]+=1
                if keep is not None: keep.append([int(H[z]) for z in Z])
        for h in range(start,n):
            c2=c+inn[:,h]; w2=w+W[h]
            if (c2>lim).any() or w2[h]>t[h] or any(w2[z]>t[z] for z in Z): continue
            go(h+1,Z+[h],c2,w2)
    go(0,[],np.zeros(len(tab),int),np.zeros(n,int)); return n,int(big.sum()),delta,dict(cnt),round(time.time()-t0)
if __name__=="__main__":
    from sixtriples import matrix
    rows=json.load(open(sys.argv[1]+'/structures_18.json'))
    for i in map(int,sys.argv[2].split(',')):
        try: print(i,run(matrix(rows[i])[2],float(sys.argv[3])),flush=True)
        except TimeoutError: print(i,'time',flush=True)
