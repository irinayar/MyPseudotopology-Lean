"""Check of Theorem 4.18(3) of PVGnine by direct sums over pairs, for all primes 7 <= p < 114 and every allowed t.
usage: python formula_check.py        prints the number of mismatches (expected 0)"""
from math import comb
bad=0; cases=0
for p in [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]:
    h=(p-1)//2; R={x*x%p for x in range(1,p)}; chi=lambda a:0 if a%p==0 else (1 if a%p in R else -1)
    inv2=pow(2,p-2,p)
    for t in [0]+[x for x in range(1,p) if x not in R]:
        D=sorted((R-{1})|{t})
        for r in range(1,h):
            e=2*r; P=sum(pow(x-y,e,p) for x in D for y in D)%p
            if e!=h:
                C=comb(e,h) if e>h else 0
                F=(1+C*(-1)**(e-h)-pow(t,e,p)-(C*pow(-t,e-h,p) if e>h else 0)-2*pow(1-t,e,p))%p
            else:
                F=(p-inv2)%p if t==0 else (5*inv2-2*chi(1-t))%p
            bad+=P!=F; cases+=1
        if p%4==1:
            g2=sum(chi(x-y) for x in D for y in D); G=h//2 if t==0 else 1-h//2-chi(t-1)
            bad+=g2!=2*G; cases+=1
print('cases',cases,'mismatches',bad)
