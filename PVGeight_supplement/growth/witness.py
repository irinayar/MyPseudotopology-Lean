# Exact check of the rational rows for 36, 100, 324 sites (integers only).
import json,numpy as np
from fractions import Fraction as F
from math import isqrt,gcd
for n in (36,100,324):
    o=json.load(open(f"rows{n}.json")); N,C,q,X=o["N"],o["C"],o["denominator"],o["numerators"]
    assert n==4*N and all(N%c==0 for c in C) and sum(F(1,c) for c in C)==4-F(1,N)
    lab=[i for i,c in enumerate(C) for _ in range(1+N//c)]; X=np.array(X,dtype=object); r=len(X)
    assert X.shape==(n+len(C)-1,n)==(r,n) and max(abs(v) for v in X.flat)**2<=n*q*q<2**62
    Y=X.astype(np.int64); G=Y@Y.T       # |entries| <= n q^2 < 2^62 by Cauchy-Schwarz once the diagonal is right
    assert all(sum(int(v)**2 for v in x)==n*q*q for x in X)
    for i in range(r):
        for j in range(r): assert int(G[i,j])==(n*q*q if i==j else -4*C[lab[i]]*q*q if lab[i]==lab[j] else 0)
    assert not Y.sum(1).any()
    # sum P_x x x^T = lam(I-J/n), P_x=lam/(n+4c)
    den=1
    for c in set(C): den=den*(n+4*c)//gcd(den,n+4*c)
    W=np.array([den//(n+4*C[l]) for l in lab],dtype=object); M=(X*W[:,None]).T@X
    assert all(n*M[i,j]==den*q*q*(n*(i==j)-1) for i in range(n) for j in range(n))
    print("ok",n,"rows",r,"denominator",q,"entries of absolute value 1:",int((abs(Y)==q).sum()),"of",r*n)
