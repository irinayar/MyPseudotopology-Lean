from math import gcd
from fractions import Fraction
# Independent test: iterate integer V (not cuts), compute modular inverse,
# mark every d with integer distance bound; include M>N^2 and N<q.
count=0; windows=0; equality=0; tight=None
for p in range(2,9):
 for q in range(p+1,13):
  if gcd(p,q)!=1: continue
  for N in range(1,31):
   for M in (N*N,N*N+1,N*N+q):
    ds=M//p
    if not ds: continue
    masks=set(); P=Q=1
    for V in range(1,M+1):
     if V==P*p: P*=p
     if V==Q*q: Q*=q
     if V>=N: masks.add((P,pow(Q,-1,P)))
    for d in range(1,ds+1):
     best=Fraction(0)
     for P,u in masks:
      r=(d*u)%P
      best=max(best,Fraction(min(r,P-r),P))
     assert best>=Fraction(1,q+1),(p,q,N,M,d,best)
     if best==Fraction(1,q+1): equality+=1
     count+=1
    windows+=1
print('windows',windows,'cases',count,'exact threshold equality',equality)
