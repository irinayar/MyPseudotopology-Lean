# Independent check of Lemma 2.2 (A_min as the least denominator of a rational in I_T(q) or I_U(q)) for all odd q <= 4001.
# Direct method: smallest A with an integer L in the exact window (integer arithmetic).
# Interval method: least denominator of a rational in the interval (log2 q, log2(q+1)] resp. [log2(q-1), log2 q), found by the Stern-Brocot descent
# with endpoints as exact rationals approximating the logs to 120 digits (the endpoints are irrational except for powers of 2, treated exactly).
from decimal import Decimal, getcontext
from fractions import Fraction
import math, sys
getcontext().prec=140
LN2=Decimal(2).ln()
def lg(n): return Decimal(n).ln()/LN2
def is_pow2(n): return n>0 and n&(n-1)==0
def direct_T(q):
    A=1
    while True:
        qa=q**A; L=qa.bit_length()
        if 2**L<=(q+1)**A: return A
        A+=1
def direct_U(q):
    A=1
    while True:
        qm=(q-1)**A; L=(qm-1).bit_length() if qm>1 else 0
        if 2**L<q**A: return A
        A+=1
def simplest_in(lo,hi,lo_closed,hi_closed):
    # least denominator rational in the interval with endpoints lo<hi (Fractions); Stern-Brocot search with exact comparisons
    def inside(x):
        return (x>lo or (lo_closed and x==lo)) and (x<hi or (hi_closed and x==hi))
    # integers
    n=math.floor(lo)
    for c in (n,n+1):
        if inside(Fraction(c)): return 1
    # Stern-Brocot between floor(lo) and floor(lo)+1
    a,b,c,d=n,1,n+1,1
    while True:
        m=Fraction(a+c,b+d)
        if inside(m): return m.denominator
        if m<=lo and not (lo_closed and m==lo) or (m==lo): a,b=m.numerator,m.denominator
        else: c,d=m.numerator,m.denominator
def frac(x): return Fraction(x)
bad=0;n=0
for q in range(3,4002,2):
    # T: (log2 q, log2(q+1)] ; endpoints
    lo=Fraction(Decimal(lg(q))); hi=Fraction(Decimal(lg(q+1)))
    dT=direct_T(q)
    hi_int=is_pow2(q+1)
    if hi_int: hi=Fraction(int(math.log2(q+1)))
    iT=simplest_in(lo,hi,False,True)
    lo=Fraction(Decimal(lg(q-1))); hi=Fraction(Decimal(lg(q)))
    if is_pow2(q-1): lo=Fraction(int(math.log2(q-1)))
    dU=direct_U(q)
    iU=simplest_in(lo,hi,True,False)
    n+=1
    if (dT,dU)!=(iT,iU):
        bad+=1; print('MISMATCH',q,dT,iT,dU,iU)
print('odd q checked',n,'mismatches',bad)
