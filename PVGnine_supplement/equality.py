"""Rows excluded by equality in condition (d): if a is an integer vector with an odd sum and a^T H a = 180, then every further pattern
Y=(1,z) of the law has a.Y = 1 or -1.  The vectors a are found with
floating-point numbers and then tested with integers.  It also looks for an odd a with a^T H a < 180, which would contradict (d).
Use: python equality.py 4   (number of processes)"""
import sys,json,itertools as it,numpy as np
from fractions import Fraction as F
from multiprocessing import Pool
import classes12 as cs
_b=np.array(list(it.combinations(range(18),9))); Z=-np.ones((len(_b),18),dtype=np.int64); Z[np.arange(len(_b))[:,None],_b]=1
Z=np.hstack([np.ones((len(Z),1),dtype=np.int64),Z])
BASE=np.zeros((19,19),dtype=np.int64); BASE[0,0]=340; BASE[1:,1:]=360*np.eye(18,dtype=np.int64)-20
def split(H):
    """unimodular U with U H U^T = diag block (positive definite) + 0; returns the rows of U giving the image lattice and kernel rows"""
    n=len(H); M=[list(map(int,r)) for r in H]; U=[[int(i==j) for j in range(n)] for i in range(n)]; r=0
    for c in range(n):      # row echelon form of H by integer row operations
        while True:
            nz=[i for i in range(r,n) if M[i][c]]
            if not nz: break
            p=min(nz,key=lambda i:abs(M[i][c])); M[r],M[p]=M[p],M[r]; U[r],U[p]=U[p],U[r]
            for i in range(r+1,n):
                q=M[i][c]//M[r][c]
                if q: M[i]=[x-q*y for x,y in zip(M[i],M[r])]; U[i]=[x-q*y for x,y in zip(U[i],U[r])]
            if not any(M[i][c] for i in range(r+1,n)): r+=1; break
        if r==n: break
    return np.array(U[:r],dtype=object),np.array(U[r:],dtype=object)
def lll(B,H):
    """simple exact LLL for the form H on the rows of B"""
    B=[b.copy() for b in B]; n=len(B)
    def gs():
        G=[[int(b@H@c) for c in B] for b in B]; mu=[[F(0)]*n for _ in range(n)]; d=[F(0)]*n; r=[[F(0)]*n for _ in range(n)]
        for i in range(n):
            for j in range(i+1):
                r[i][j]=F(G[i][j])-sum(mu[j][k]*r[i][k] for k in range(j))
                if j<i: mu[i][j]=r[i][j]/d[j]
            d[i]=r[i][i]
        return mu,d
    k=1; mu,d=gs()
    while k<n:
        for j in range(k-1,-1,-1):
            q=round(mu[k][j])
            if q:
                B[k]=B[k]-q*B[j]
                for t in range(j): mu[k][t]-=q*mu[j][t]
                mu[k][j]-=q
        if d[k]>=(F(3,4)-mu[k][k-1]**2)*d[k-1]: k+=1
        else: B[k],B[k-1]=B[k-1],B[k]; mu,d=gs(); k=max(k-1,1)
    return B,mu,d
def one(z):
    q,(i,c,v)=z; X=np.array(cs.pat(cs.A[i],c)).astype(np.int64); v=np.array(v,dtype=np.int64); X1=np.hstack([np.ones((len(X),1),dtype=np.int64),X])
    H=BASE-(X1.T*v)@X1; assert H[0,0]==180
    Bo,K=split(H.astype(object)); K=K.astype(np.int64); assert (H@K.T==0).all() and (K.sum(1)%2==0).all()
    Y=Z[(Z@K.T==0).all(1)]; B,mu,d=lll(list(Bo),H.astype(object)); n=len(B); assert min(d)>0
    par=[int(b.sum())%2 for b in B]; out=[]; x=[0]*n; dl=[float(t) for t in d]; ml=[[float(t) for t in r] for r in mu]; low=[0]
    def rec(j,m,p):
        if j<0:
            if p: a=sum(x[k]*B[k] for k in range(n)); w=int(a@H@a); low.append(w) if w<180 else None; (out.append(a) if w==180 else None)
            return
        s=sum(ml[k][j]*x[k] for k in range(j+1,n)); t=(max(m,0)/dl[j])**.5+1e-6
        for y in range(int(np.ceil(-t-s)),int(np.floor(t-s))+1): x[j]=y; rec(j-1,m-dl[j]*(y+s)**2,(p+par[j]*y)%2)
        x[j]=0
    rec(n-1,180+1e-6,0); A=np.array(out,dtype=np.int64).reshape(-1,19)
    assert (np.einsum('ab,bc,ac->a',A,H,A)==180).all() and (A.sum(1)%2==1).all()
    return q,len(Y),len(A)//2,int((np.abs(A@Y.T)==1).all(0).sum()),len(low)-1
if __name__=='__main__':
    J=list(enumerate(json.load(open('sets12.json'))))
    with Pool(int(sys.argv[1])) as p: R=sorted(p.imap_unordered(one,J,chunksize=4))
    print('sets',len(R),'patterns',sum(r[1] for r in R),'after equality',sum(r[3] for r in R),'per set',min(r[3] for r in R),max(r[3] for r in R),'pairs +-a',min(r[2] for r in R),max(r[2] for r in R),'odd vectors below 180:',sum(r[4] for r in R))
