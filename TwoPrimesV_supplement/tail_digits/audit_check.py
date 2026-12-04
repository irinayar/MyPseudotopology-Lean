from itertools import product
from fractions import Fraction
from math import prod

def val(x,r):
    v=0
    while x%r==0:
        v+=1; x//=r
    return v

def primes(p):
    return [r for r in range(2,p+1) if p%r==0 and all(r%d for d in range(2,int(r**.5)+1))]

# Each signed coefficient has absolute value < p, units coefficient nonzero.
# Check the exact equivalent integer inequalities of Lemma 6.20.
expansions=steps=0
for p in range(2,8):
    for digits in product(range(1-p,p),repeat=4):
        if digits[0]==0: continue
        ks=[k for k,d in enumerate(digits) if d]
        B=sum(d*p**k for k,d in enumerate(digits))
        assert B!=0
        for r in primes(p):
            expansions+=1
            v=val(B,r); a=val(p,r)
            for t,k in enumerate(ks):
                if p**(k+1)<r**v:
                    steps+=1
                    assert t+1<len(ks)
                    assert r**(a*ks[t+1])<p**(k+1)

# All words of length 5 in bases 2..7, interpreted as first five digits.
# Changes use the fifth digit as the frozen tail. Nonzero uses usual prefix.
words=0
for p in range(2,8):
    for a in product(range(p),repeat=5):
        words+=1
        for N in range(5):
            T=sum((Fraction(a[k-1],p**k) for k in range(1,N+1)),Fraction())+Fraction(a[N],(p-1)*p**N)
            m=max([k for k in range(1,N+1) if a[k]!=a[k-1]]+[0])
            B=a[0]*p**m+sum((a[k]-a[k-1])*p**(m-k) for k in range(1,m+1))
            assert (p-1)*p**m*T==B
            if m: assert B%p!=0
            n=min(j for j in range(N+1) if ((p-1)*p**j*T).denominator==1)
            assert n==m
            T0=sum((Fraction(a[k-1],p**k) for k in range(1,N+1)),Fraction())
            m0=max([k for k in range(1,N+1) if a[k-1]]+[0])
            B0=sum(a[k-1]*p**(m0-k) for k in range(1,m0+1))
            assert p**m0*T0==B0
            if m0: assert B0%p!=0
            assert min(j for j in range(N+1) if (p**j*T0).denominator==1)==m0
print('PASS signed expansion/prime pairs:',expansions,'triggered steps:',steps)
print('PASS digit words:',words,'cut/type pairs:',words*10)
