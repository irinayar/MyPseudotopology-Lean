# exact check of every number in the hand proof for (n,r)=(18,26) and (30,38)
from fractions import Fraction as F
import itertools
def chk(n):
    r=n+8; t=(n-6)//4; g=n//t; M=F(n-2,(n-1)*(n+2)); kap=6-F(8,n-2); j=1-F(4,n-2)
    Sq=r-1/M; assert kap-j==Sq                       # diagonal of sum q x x^T
    # row sums zero
    assert (r+2)-2*n+4*(t-1)==0 and kap-j*n+4*(t-1)==0
    # block sums: t*(..)
    n2=g*(t*(r+2)-2*t*t+4*t*(t-1)); q2=g*(t*kap-j*t*t+4*t*(t-1))
    print("n",n,"t",t,"groups",g,"sum q",Sq,"sum |s|^2",n2,"sum q|s|^2",q2,"dev eigenvalue",kap-4)
    c0=F(n*n-4,32)
    types={}
    for s in itertools.product(range(-t,t+1,2),repeat=g):
        if sum(s)==0: types[sum(x*x for x in s)]=types.get(sum(x*x for x in s),0)+1
    for S2 in sorted(types):
        rhsn=F((r+2)*n+4*(S2-n*1) - n*n-4*(r-1),32); rhsq=F(1)*(kap*n+4*(S2-n)-4*Sq)/32
        dev=n-F(S2,t); print("  |s|^2",S2,"sum w",rhsn,"rhs q",rhsq,"q<=",(kap-4)/dev if dev else None, "or",rhsq/c0)
chk(18); chk(30)
print([ (k,k*k-11*k+44) for k in range(9)])
