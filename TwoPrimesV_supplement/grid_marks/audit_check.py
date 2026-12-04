from itertools import product
from math import gcd
from fractions import Fraction

def valuation(a,r):
    assert a != 0
    a=abs(a); e=0
    while a%r==0:
        a//=r; e+=1
    return e

def primes(b):
    return [r for r in range(2,b+1) if b%r==0 and all(r%d for d in range(2,int(r**.5)+1))]

words=chains=carry=0
for b in range(2,9):
    for m in range(5):
        for w in product(range(b),repeat=m):
            for tail in range(b):
                a=0
                for d in w: a=b*a+d
                T=Fraction((b-1)*a+tail,(b-1)*b**m)
                h=T.denominator
                n=0
                while ((b-1)*b**n)%h: n+=1
                assert 2**n<=h
                arr=w+(tail,)
                last=max((k for k in range(1,m+1) if arr[k-1]!=arr[k]),default=0)
                assert n==last
                if n>0:
                    B=(b-1)*b**n*T
                    assert B.denominator==1
                    B=B.numerator
                    dks=[(n-k,arr[k]-arr[k-1]) for k in range(1,n+1) if arr[k]!=arr[k-1]]
                    if arr[0]: dks.append((n,arr[0]))
                    dks.sort()
                    assert dks[0][0]==0 and sum(d*b**k for k,d in dks)==B
                    for r in primes(b):
                        v=valuation(B,r)
                        S=0
                        for i,(k,d) in enumerate(dks):
                            S+=d*b**k
                            assert 0<abs(S)<b**(k+1)
                            if b**(k+1)<r**v:
                                assert i+1<len(dks)
                                assert r**(dks[i+1][0]*valuation(b,r))<b**(k+1)
                                chains+=1
                # usual digits via floor extraction, including T=1
                rem=T%1; digits=[]
                for _ in range(m+3):
                    rem*=b; d=rem.numerator//rem.denominator; digits.append(d); rem-=d
                assert len(set(digits[m+1:]))==1
                ordinary=sum(x!=y for x,y in zip(digits,digits[1:]))
                assert ordinary<=sum(x!=y for x,y in zip(arr,arr[1:]))+2
                carry+=tail==b-1
                words+=1
print('constant-tail words',words,'strict valuation-chain checks',chains,'maximal-tail carry controls',carry)
# Abstract finite check of last-empty-window counting.  A mark count per
# window is compressed to 0/1 for these tests; proof allows arbitrary counts.
count=0; allpatterns=0
for L in range(1,15):
    for bits in product((0,1),repeat=L):
        allpatterns+=1
        for d in [Fraction(1,3),Fraction(1,2),Fraction(3,4),Fraction(1),Fraction(5,4)]:
            for C in [0,1]:
                prefix=0; valid=True
                for j,v in enumerate(bits):
                    if not v and prefix<d*j-C: valid=False; break
                    prefix+=v
                if valid:
                    assert prefix>=min(d,1)*L-C-max(d,1)
                    count+=1
print('binary patterns',allpatterns,'admissible rational counting controls',count)
