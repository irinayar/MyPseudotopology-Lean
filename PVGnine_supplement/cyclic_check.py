"""Exact check of the laws found by cyclic_search.py.   usage: python cyclic_check.py datafile [direct]

A line of the file has the number n and k=n/2 sets B of k sites as hexadecimal numbers. The sites are 0,...,m-1 with m=n-1
and the fixed site m. Each B stands for the m patterns that are 1 exactly on B+t, t modulo m.
For each line the program checks with integers:
(a) the k equations sum_B w_B a_B(d) = (n-2)/4, where a_B(d) is the number of t with {0,d} in B+t (d=1,...,(m-1)/2, and d = the
    fixed site), have exactly one solution w, and all w_B are positive (elimination without fractions);
(b) for each divisor e of m the k x k matrix with the entries sum of z^t over the t with {0,d} in B+t, where z is a primitive
    e-th root of unity, is invertible; the program uses an element z of order e modulo a prime L = 1 mod m.
Then the vectors phi(x) of the km = n(n-1)/2 patterns are linearly independent and these patterns are the support of a law.
With the word direct it also computes, for n <= 40, the rank of all n(n-1)/2 vectors phi(x) modulo a prime in the plain way
and checks the law pair by pair."""
import sys, math
from fractions import Fraction
import numpy as np
def prime(x): return x>1 and all(x%d for d in range(2,int(x**.5)+1))
def solve(M,b):
    """M w = b for an integer matrix; returns (numerators, denominator) or None"""
    k=len(M); A=[list(map(int,r))+[int(c)] for r,c in zip(M,b)]; last=1
    for i in range(k):
        j=next((j for j in range(i,k) if A[j][i]),None)
        if j is None: return None
        A[i],A[j]=A[j],A[i]; a=A[i][i]; Ri=A[i]
        for j in range(k):
            if j!=i:
                R=A[j]; c=R[i]; A[j]=[0]*(i+1)+[(a*u-c*v)//last for u,v in zip(R[i+1:],Ri[i+1:])]
        last=a                                        # Gauss-Jordan without fractions (Bareiss). After step i every row j != i
                                                      # is 0 in columns 0..i, so the earlier diagonal entries are overwritten by 0.
                                                      # The common pivot of all rows is implicit: at the end it is last, and
                                                      # w_i = A[i][k]/last. (Comment corrected after audit Hourly011641.)
    return [A[i][k] for i in range(k)],last
def invertible(M,L):
    M=M.copy()%L; k=len(M)
    for i in range(k):
        nz=np.flatnonzero(M[i:,i])
        if len(nz)==0: return False
        j=i+int(nz[0])
        if j!=i: M[[i,j]]=M[[j,i]]
        M[i]=M[i]*pow(int(M[i,i]),-1,L)%L; M[i+1:]=(M[i+1:]-M[i+1:,i:i+1]*M[i])%L
    return True
def rank(M,L):
    M=M.copy()%L; r=0
    for c in range(M.shape[1]):
        nz=np.flatnonzero(M[r:,c])
        if len(nz)==0: continue
        j=r+int(nz[0]); M[[r,j]]=M[[j,r]]; M[r]=M[r]*pow(int(M[r,c]),-1,L)%L; M[r+1:]=(M[r+1:]-M[r+1:,c:c+1]*M[r])%L; r+=1
        if r==len(M): break
    return r
def check(n,sets,direct):
    m=n-1; k=n//2; h=(m-1)//2; assert n%2==0 and len(sets)==k and all(len(B)==k and max(B)<n for B in sets)
    def times(B):
        Z=[b for b in B if b<m]; Q=set(Z); T=[[b for b in Z if (b+d)%m in Q] for d in range(1,h+1)]   # 0 in B+t: t=-b
        return [Z if m in B else []]+T
    T=[times(B) for B in sets]
    M=[[4*len(T[o][d]) for o in range(k)] for d in range(k)]; s=solve(M,[n-2]*k); assert s
    w=[Fraction(a,s[1]) for a in s[0]]; assert min(w)>0 and sum(w)==1
    for d in range(k): assert sum(w[o]*len(T[o][d]) for o in range(k))==Fraction(n-2,4)
    L=10**6//m*m+1
    while not prime(L): L+=m
    f=[l for l in range(2,m+1) if m%l==0 and prime(l)]
    z=next(y for y in (pow(g,(L-1)//m,L) for g in range(2,L)) if all(pow(y,m//l,L)!=1 for l in f))
    for e in [e for e in range(1,m+1) if m%e==0]:
        y=pow(z,m//e,L); pw=np.array([pow(y,-b%m,L) for b in range(m)],dtype=np.int64)
        assert invertible(np.array([[int(pw[t].sum())%L if t else 0 for t in r] for r in T],dtype=np.int64),L),(n,e)
    if direct and n<=40:
        pat=[({(b+t)%m if b<m else m for b in B},w[o]/m) for o,B in enumerate(sets) for t in range(m)]
        X=np.array([[int(i in S) for i in range(n)] for S,_ in pat],dtype=np.int64); I,J=np.triu_indices(n,1)
        assert rank(X[:,I]*X[:,J],1000003)==n*m//2
        den=1
        for _,p in pat: den=den*p.denominator//math.gcd(den,p.denominator)
        v=np.array([int(p*den) for _,p in pat],dtype=object); G=(X.astype(object)*v[:,None]).T@X.astype(object)
        assert all(Fraction(G[i,j],den)==(Fraction(1,2) if i==j else Fraction(n-2,4*(n-1))) for i in range(n) for j in range(n))
    return min(w)
if __name__=='__main__':
    seen=[]
    for line in open(sys.argv[1]):
        a=line.split(); n=int(a[0]); assert n not in seen; B=[{i for i in range(n) if int(x,16)>>i&1} for x in a[1:]]
        assert all(int(x,16)>>n==0 for x in a[1:]); w=check(n,B,len(sys.argv)>2); seen.append(n)
        print(n,'ok, smallest weight %.2e'%float(w),flush=True)
    print('checked:',len(seen),'values of n, from',min(seen),'to',max(seen),'every even number' if sorted(seen)==list(range(min(seen),max(seen)+1,2)) else 'WITH GAPS')
