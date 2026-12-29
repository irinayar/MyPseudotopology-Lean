"""Laws with 29 classes on 18 sites and a symmetry of odd prime order p with c cycles, a orbits of p classes, b fixed classes.
Part 1 (integers and fractions): the case list of the theorem. Part 2 (floating point): the identities of the proof on random invariant boundary laws."""
import os; os.environ["OPENBLAS_NUM_THREADS"]="1"
import itertools,sys
from fractions import Fraction as F
from math import comb
def fixedclasses(p,c):
    "number of classes of balanced patterns that are constant on all cycles"
    f=18-p*c; n=0
    for e in itertools.product((1,-1),repeat=c):
        t=-p*sum(e)
        if abs(t)<=f and (f+t)%2==0: n+=comb(f,(f+t)//2)
    return n//2
left=[]
for p in (3,5,7,11,13,17):
    for c in range(1,18//p+1):
        dim=17-(p-1)*c
        for a in range(0,29//p+1):
            b=29-p*a; why=None
            if b>a+5: continue
            if a+b<dim: why='rank'
            elif a+b==dim: why='rank, equality'
            elif b>fixedclasses(p,c): why='only %d fixed classes'%fixedclasses(p,c)
            elif p==5 and c==2 and b==a+5:
                m=F(2,17); d=F(-25,17)+25*m      # both cycles have opposite signs in all fixed classes
                if abs(d)>1-m: why='two cycles: %s > %s'%(abs(d),1-m)
            elif p==3:
                ks=[(C+a-b)//4 for C in (-3,1,5) if (C+a-b)%4==0 and C+a-b>=0]; M=F(27,17*(27-4*c)); ks=[k for k in ks if (a-k)*M>=F(27,34)]
                if not ks: why='mass of the orbits'
                elif ks==[0]:
                    m=F(7,34); E=a+2*c-F(27,2)
                    if E<F(289,81)*m*(1-m): why='trace: %s < %s'%(E,F(289,81)*m*(1-m))
            print(p,'c',c,'(a,b)',(a,b),why or 'left')
            if not why: left.append((a,b,c))
print('left (a,b,c):',left)
import numpy as np
from scipy.optimize import linprog
Y=np.array([[1 if (i==0 or i in s) else -1 for i in range(18)] for s in map(set,itertools.combinations(range(1,18),8))]); key={tuple(y):i for i,y in enumerate(Y)}
rng=np.random.default_rng(5); iu=np.triu_indices(18,1); worst=0; low=9
for c in range(3,7):
    s=np.arange(18)
    for z in range(c): s[3*z:3*z+3]=[3*z+1,3*z+2,3*z]
    im=lambda y:tuple(y[s]*y[s][0]); orb=[]; seen=set()
    for i,y in enumerate(Y):
        if i in seen: continue
        j=key[im(y)]; k=key[im(Y[j])]; o=sorted({i,j,k}); seen|=set(o); orb.append(o)
    for trial in range(6):
        sub=[orb[i] for i in rng.choice(len(orb),1500,replace=False)]+[o for o in orb if len(o)==1]; V=np.array([sum(np.outer(Y[i],Y[i])[iu] for i in o)/len(o) for o in sub]).T
        A=np.vstack([V,np.ones(len(sub))]); A,ix=np.unique(np.round(A,9),axis=0,return_index=True); full=np.concatenate([-np.ones(153)/17,[1]])[ix]
        r=linprog(rng.random(len(sub)),A_eq=A,b_eq=full,method='highs')
        if r.status: print('no law in this sample',c); continue
        u=[(o,w) for o,w in zip(sub,r.x) if w>1e-9]; m=sum(w for o,w in u if len(o)==1); a=sum(len(o)==3 for o,_ in u); b=len(u)-a
        X=np.array([(Y[o[0]]+Y[o[0]][s]+Y[o[0]][s][s])/3 for o,_ in u]); w=np.array([w for _,w in u]); G=np.sqrt(np.outer(w,w))*(X@X.T)*17/18
        fx=np.array([len(o)==1 for o,_ in u]); R=np.eye(len(u))-G; errs=[abs(G@G-G).max(),abs(np.trace(G)-(17-2*c)),abs(R[~fx][:,~fx].trace()-(a+2*c-17+17*m)),abs(R[fx][:,fx].trace()-(b-17*m))]
        for z in range(c): errs.append(abs(sum(w for (o,w) in u if len(set(Y[o[0]][3*z:3*z+3]))==1)-7/34))
        cross=(G[fx][:,~fx]**2).sum(); lb=289/81*m*(1-m); worst=max(worst,*errs); low=min(low,cross-lb,a+2*c-17+17*m-cross,b-17*m-cross)
        print('c',c,'orbits',a,'fixed',b,'mass fixed %.4f'%m,'cross %.4f >= %.4f'%(cross,lb))
print('largest error of the identities %.1e, smallest slack of the inequalities %.4f'%(worst,low))
