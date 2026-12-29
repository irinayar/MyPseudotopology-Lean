# exact check of the laws found, and the table of outcomes
import json,sys
from fractions import Fraction as F
from collections import Counter
def exact(n,orb):
    pats=[]; 
    for ms,q in orb:
        f=F(q).limit_denominator(3000); pats+=[(m,f) for m in ms]
    assert len({m for m,_ in pats})==len(pats)
    V=[([1 if (m>>i)&1 else -1 for i in range(n)],f) for m,f in pats]
    ok=sum(f for _,f in V)==1 and all(f>0 and sum(x)==0 for x,f in V)
    ok&=all(sum(f*x[i] for x,f in V)==0 for i in range(n))
    ok&=all(sum(f*x[i]*x[j] for x,f in V)==F(-1,n-1) for i in range(n) for j in range(i))
    return ok,len(pats),sorted(Counter(f for _,f in V).items())
for n in (12,14,18):
    for r in json.load(open(f"run1_found{n}.json")):
        o=exact(n,r[6]); print(n,r[0],r[1],*o[:2],[f"{c} x {f}" for f,c in o[2]]); assert o[0]
T={}
for fn,n,t in [("run1_12",12,18),("run1_14",14,22),("sym14",14,21),("all14_21_8",14,21),("run1_16",16,26),("all16_25_12",16,25),("run1_18",18,30),("sym18",18,29),("all18_29_16",18,29),("run1_20",20,30),("sym20",20,29),("all20_29_20",20,29)]:
    R=[json.loads(l) for l in open(fn+".txt") if l.strip().endswith("]")]; print(fn,"n",n,"at most",t,"patterns; cases",len(R),dict(Counter(r[4] for r in R)),"groups decided",len({r[0] for r in R if r[4] in("none","LPinf","FOUND")}))
