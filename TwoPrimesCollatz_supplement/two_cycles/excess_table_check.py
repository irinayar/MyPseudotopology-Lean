# Independent replay of Table 7 of the core (largest excess A_min - (ln2/2) q per octave 2^m < q < 2^(m+1), odd q, both maps) for m <= 16,
# using Lemma 2.2: A_min = least denominator of a rational in I_T(q) = (log2 q, log2(q+1)] resp. I_U(q) = [log2(q-1), log2 q).
# Usage: python -I excess_table_check.py [MMIN MMAX]   (default 2 16; the table of the article goes to 18)
# Method: simplest fraction in an interval (continued fraction recursion, exact Fractions, endpoints = 70-digit logarithms; endpoints that are integers are exact).
from decimal import Decimal, getcontext
from fractions import Fraction
import math, sys, time
getcontext().prec=70
LN2=Decimal(2).ln()
def is_pow2(n): return n>0 and n&(n-1)==0
def lg(n):
    if is_pow2(n): return Fraction(n.bit_length()-1)
    return Fraction(Decimal(n).ln()/LN2)
def simplest(lo,hi,loc,hic):
    # least-denominator rational in the interval (endpoints Fractions or hi=None for +infinity); returns (num,den)
    f=lo.numerator//lo.denominator
    if lo==f and loc: c=f
    else: c=f+1
    if hi is None or c<hi or (c==hi and hic): return (c,1)
    # interval inside (f,f+1): take reciprocals of (x-f)
    nlo=Fraction(1)/(hi-f)         # hi>f here
    nloc=hic
    if lo==f: nhi=None; nhic=False
    else: nhi=Fraction(1)/(lo-f); nhic=loc
    n,d=simplest(nlo,nhi,nloc,nhic)
    # x = f + 1/(n/d) = f + d/n
    return (f*n+d,n)
def amin_T(q): return simplest(lg(q),lg(q+1),False,True)[1]
def amin_U(q): return simplest(lg(q-1),lg(q),True,False)[1]
# self-test against the direct window computation for small q
def direct_T(q):
    A=1
    while True:
        L=(q**A).bit_length()
        if 2**L<=(q+1)**A: return A
        A+=1
def direct_U(q):
    A=1
    while True:
        qm=(q-1)**A; L=(qm-1).bit_length() if qm>1 else 0
        if 2**L<q**A: return A
        A+=1
bad=0
for q in range(3,3001,2):
    if (amin_T(q),amin_U(q))!=(direct_T(q),direct_U(q)): bad+=1; print('SELFTEST MISMATCH',q)
print('self-test odd q<=3001, mismatches',bad); sys.stdout.flush()
c=math.log(2)/2
t0=time.time()
rows={}
MMIN=int(sys.argv[1]) if len(sys.argv)>1 else 2
MMAX=int(sys.argv[2]) if len(sys.argv)>2 else 16
for m in range(MMIN,MMAX+1):
    bT=(-1e9,0); bU=(-1e9,0)
    for q in range(2**m+1,2**(m+1),2):
        aT=amin_T(q); aU=amin_U(q)
        if aT-c*q>=aT*0+bT[0]: 
            if aT-c*q>bT[0]: bT=(aT-c*q,q)
        if aU-c*q>bU[0]: bU=(aU-c*q,q)
        if not (aT<c*q+1 and aU<c*q+1): print('BOUND VIOLATED',q,aT,aU)
    rows[m]=(bT,bU)
    print(m,'T: q=%d excess %.4f | U: q=%d excess %.4f'%(bT[1],bT[0],bU[1],bU[0]),' t=%.0fs'%(time.time()-t0)); sys.stdout.flush()
