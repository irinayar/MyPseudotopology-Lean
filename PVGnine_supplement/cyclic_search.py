"""Searches boundary laws on n sites with n(n-1)/2 patterns and linearly independent vectors phi(x), invariant under a rotation.
usage: python cyclic_search.py first last outputfile

The sites are 0,...,m-1 with m=n-1, and one more site m that the rotation t -> t+1 mod m does not move. Every orbit of patterns
is given by one set B of n/2 sites, written as a hexadecimal number whose bit i says whether site i is in B.
For each even n the program takes random sets B, finds k=n/2 of them whose orbits carry a boundary law (nonnegative least
squares in floating point), and writes them into the output file. The proof is the exact check in cyclic_check.py."""
import sys, random
import numpy as np
def row(B,n):
    m=n-1; z=np.zeros(m); z[[b for b in B if b<m]]=1
    a=np.array([z@np.roll(z,d) for d in range(1,(m+1)//2)])
    return np.concatenate([[z.sum() if m in B else 0],a])
def nnls(A,b,limit):
    """Lawson and Hanson; A has the columns to choose from"""
    N=A.shape[1]; P=np.zeros(N,bool); x=np.zeros(N)
    for _ in range(limit):
        w=A.T@(b-A@x); w[P]=-1
        j=int(w.argmax())
        if w[j]<1e-9: break
        P[j]=True
        while True:
            I=np.flatnonzero(P); s=np.linalg.lstsq(A[:,I],b,rcond=None)[0]
            if (s>1e-12).all(): break
            bad=s<=1e-12; a=(x[I][bad]/(x[I][bad]-s[bad])).min(); x[I]+=a*(s-x[I]); P[I[x[I]<1e-12]]=False; x[~P]=0
        x[:]=0; x[I]=s
    return x
if __name__=='__main__':
    lo,hi=int(sys.argv[1]),int(sys.argv[2]); f=open(sys.argv[3],'a',newline='\n')
    for n in range(lo,hi+1,2):
        k=n//2
        for trial in range(50):
            rng=random.Random(1000*n+trial); sets=[rng.sample(range(n),k) for _ in range(5*k)]
            A=np.array([row(set(B),n) for B in sets]).T; b=np.full(k,(n-2)/4)
            s=np.sqrt(k); M=(A-b[:,None])/s; M=np.vstack([M,np.ones(len(sets))]); c=np.zeros(k+1); c[-1]=1
            x=nnls(M,c,40*k); I=np.flatnonzero(x); r=abs(M@x-c).max()
            if len(I)==k and r<1e-7: break
        else: print(n,'NOTHING FOUND',flush=True); continue
        f.write(str(n)+' '+' '.join('%x'%sum(1<<i for i in sets[j]) for j in I)+'\n'); f.flush()
        print(n,'found, trial',trial+1,'smallest weight about %.2e'%x[I].min(),flush=True)
