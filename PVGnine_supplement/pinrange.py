"""random checks: range of the entropy left by two pins, bounds for extra pins, stability of the best dependence of the losses"""
import itertools,math,random
import numpy as np
from scipy.optimize import linprog
random.seed(31); h=lambda *D:-sum(p*math.log2(p) for p in D if p>1e-15); bad=0
for _ in range(2000):
    q=random.random()/2; p=q*random.random(); left=lambda z:h(1-p-q+z,q-z,p-z,z)-h(p+q-2*z,1-p-q+2*z); L=[left(p*k/200) for k in range(201)]
    lo=(p+q)*h(p/(p+q),q/(p+q)); f=(q-p)/(1-2*p); bad+=min(L)<lo-1e-9 or abs(L[0]-lo)>1e-9 or max(L)>h(p,1-p)+1e-9 or abs(left(p*(1-f))-h(p,1-p))>1e-9
print('entropy range of two pins, violations',bad); bad=0
for _ in range(150):
    m=random.randint(1,6); p=sorted((random.random() for _ in range(m)),reverse=True); O=list(itertools.product((0,1),repeat=m)); A=[[1]*len(O)]+[[o[i] for o in O] for i in range(m)]
    for k in range(m+1):
        c=np.array([max(sum(o)-k,0) for o in O],float); lo=linprog(c,A_eq=A,b_eq=[1]+p,method='highs').fun; hi=-linprog(-c,A_eq=A,b_eq=[1]+p,method='highs').fun
        bad+=abs(lo-max(sum(p)-k,0))>1e-7 or abs(hi-sum(p[k:]))>1e-7
    best=1-sum(x/2**(i+1) for i,x in enumerate(p)); pre=np.array([float(list(o)!=sorted(o,reverse=True)) for o in O]); g=random.random()*best*.2     # largest Pr(not the first K) when the success is at least best-g
    r=linprog(-pre,A_eq=A,b_eq=[1]+p,A_ub=[[-2.0**-sum(o) for o in O]],b_ub=[g-best],method='highs'); bad+=-r.fun>2**m*g+1e-7
print('extra pins and stability, violations',bad)
