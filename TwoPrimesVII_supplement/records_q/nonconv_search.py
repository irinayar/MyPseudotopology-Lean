"""Random search for a counterexample to the strengthened records theorem of TwoPrimesVII (thm:records):
for random continued fractions [0; a1, a2, ...] with partial quotients in 1..5, compute the strict running minima of A*eps(A)
for A < 3000 on both sides (exact integers, 60 digits) and print every record A >= 2 that is not a convergent denominator of the
right parity. The output "0" (and no list) means no exception. Usage: python -I nonconv_search.py"""
import random
from fractions import Fraction
random.seed(7)
S=10**60
def cf_to_int(terms):
    x=Fraction(terms[-1]); 
    for t in reversed(terms[:-1]): x=t+1/x
    return x
found=[]
for trial in range(6000):
    terms=[0]+[random.choice([1,1,2,2,3,4,5]) for _ in range(40)]
    x=cf_to_int(terms); a=int(x*S)
    # convergents
    pm2,qm2,pm1,qm1=0,1,1,0; conv={}
    for k,t in enumerate(terms):
        p,q=t*pm1+pm2,t*qm1+qm2; conv.setdefault(q,set()).add(k%2); pm2,qm2,pm1,qm1=pm1,qm1,p,q
    for side in (0,1):
        best=None; Astar=None; recs=[]
        for A in range(1,3000):
            r=(A*a)%S; eps=(S-r) if side==1 else r; v=A*eps
            if best is None or v<best: best=v; recs.append(A)
            if Astar is None and 2*v<=S: Astar=A
        for A in recs:
            if A>1 and not (A in conv and (1-side) in conv[A] if False else (A in conv and ((1 if side==1 else 0) in conv[A]))):
                found.append((terms[:12],side,A,Astar)); break
print(len(found)); 
for f in found[:8]: print(f)
