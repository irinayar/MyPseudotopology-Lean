"""Independent check of one line of a cyclic_data file: explicit patterns, pair counts over ALL pairs, exact Fractions."""
import sys
from fractions import Fraction
def run(line):
    a=line.split(); n=int(a[0]); m=n-1; k=n//2; Bs=[[i for i in range(n) if int(x,16)>>i&1] for x in a[1:]]
    assert len(Bs)==k and all(len(B)==k for B in Bs)
    # count for each set B and each pair {i,j} (all pairs) how many translates contain it
    def tr(B,t): return {(b+t)%m if b<m else m for b in B}
    cnt=[]
    for B in Bs:
        c={}
        for t in range(m):
            T=sorted(tr(B,t))
            for x in range(len(T)):
                for y in range(x+1,len(T)): c[(T[x],T[y])]=c.get((T[x],T[y]),0)+1
        cnt.append(c)
    pairs=[(i,j) for i in range(n) for j in range(i+1,n)]
    # equations: sum_B w_B cnt_B(pair) = P for pair {0,d}, d=1..(m-1)/2, and {0,m}; w = probability per pattern
    rep=[(0,d) for d in range(1,(m+1)//2)]+[(0,m)]
    P=Fraction(n-2,4*(n-1))          # P(x_i=x_j=1) for a boundary law: (1+E x_i x_j)/4 = (1-1/(n-1))/4
    A=[[Fraction(cnt[b].get(p,0)) for b in range(k)]+[P] for p in rep]
    for i in range(k):
        r=next(r for r in range(i,k) if A[r][i]); A[i],A[r]=A[r],A[i]; piv=A[i][i]; A[i]=[x/piv for x in A[i]]
        for r in range(k):
            if r!=i and A[r][i]: f=A[r][i]; A[r]=[x-f*y for x,y in zip(A[r],A[i])]
    w=[A[i][k] for i in range(k)]
    assert all(x>0 for x in w)
    assert sum(w)*m==1, sum(w)*m                   # total probability 1
    for (i,j) in pairs:                            # every pair, not only representatives
        assert sum(w[b]*cnt[b].get((i,j),0) for b in range(k))==P
    for i in range(n):                             # fair bits
        assert sum(w[b]*sum(1 for t in range(m) if i in tr(Bs[b],t)) for b in range(k))==Fraction(1,2)
    print(n,'independent check ok, smallest probability %.3e'%float(min(w)),flush=True)
for line in open(sys.argv[1]):
    if int(line.split()[0]) in map(int,sys.argv[2:]): run(line)
