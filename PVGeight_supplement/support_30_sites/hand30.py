import numpy as np
from lp30 import *
def go(blocks,verbose=False):
    kinds,cnt,Z,mult=data(blocks); kk=[k for k,c in zip(kinds,cnt) for _ in range(c)]
    sz=np.array([a+b for a,b in kk],float); cT=np.array([a-b for a,b in kk],float)
    s=Z.sum(2); SS=(s**2).sum(1); D=n-(s**2/sz).sum(1)
    d=Z[:,:,0]-Z[:,:,1]                       # sum of c x over block
    t=(d-cT*s/sz).sum(1); g=n-(cT**2/sz).sum(); K=(cT**2).sum()
    isc=np.isclose(t**2,g*D)&(np.abs(Z).sum((1,2))==n)
    # used functional: weights S; rhs: sum S = sum_T (40-4)*sz -2 sz^2 +4 sz^2 + K
    totS=(36*sz+2*sz**2).sum()+K; totQ=((kap-4)*sz+(4-(1-eps))*sz**2).sum()+K
    totT=36*g+g*g; totQT=(kap-4)*g+g*g
    dp=D-t**2/g; 
    with np.errstate(divide='ignore'): r=np.minimum(1,np.where(dp>1e-9,(kap-4)/np.maximum(dp,1e-12),1))
    # c: class with Z=±(a,-b)
    cv=np.array([[a,-b] for a,b in kk],float); 
    key=lambda z:tuple(sorted((tuple(k),tuple(p)) for k,p in zip(kk,z)))
    kc={key(cv),key(-cv)}; ic=np.array([key(z) in kc for z in Z])&(np.abs(t)>g-1e-9)
    o=~ic
    # minimise bound: sum q S <= 39a+b totS+ c totT (+ excess of c), find min over (a,b,c) free with a+bS+ct^2>=rS for others
    best=None
    A=-np.c_[np.ones(o.sum()),SS[o],t[o]**2]; b=-(r*SS)[o]
    out=[]
    for used in (0,1):
        nn=39-used; tS=totS-used*K; tT=totT-used*g*g; tQ=totQ-used*K   # q_c<=1
        q=linprog([nn,tS,tT],A_ub=A,b_ub=b,bounds=[(None,None)]*3,method="highs"); out.append((round(q.fun,1),round(tQ,1),q.x.round(4)))
        q2=linprog([nn,tS],A_ub=A[:,:2],b_ub=b,bounds=[(None,None)]*2,method="highs"); out.append((round(q2.fun,1),"S only"))
    near=np.where(o&(dp<3))[0]
    print(blocks,"K",K,"g",round(g,2),"maxS",SS.max(),"min perp (x!=c)",round(dp[o].min(),2),"#types perp<3:",len(near)); print("   ",out,flush=True)
    return
for f in structs()[1]: go([(x,6-x) for x in f])
go([(9,0)]+[(0,3)]*7)
solve([(9,0)]+[(0,3)]*7)
