"""Exact check of the finite step in Proposition 1.22 (iii), and a test of its formula on examples.  Unit of probability: 1/170.
Nine used patterns x have v_x > 7.5.  Their pairwise products are -2 and t = -(their sum) is a balanced pattern.  Let z,w be two other
patterns of a group of six with total probability 45.  z has the products +-2 with the nine patterns, t.z=2r, t.w=2h, z.w=d in {-6,-2,2},
and l = (1/4) sum_x (x.z)(x.w).  The form 170a^2+180|u|^2-7.5 sum_x (a+x.u)^2 has on (1,z),(1,w) the inverse value K(r,h,d,l).
usage: ninehigh.py    needs types8.pkl (from fewtypes.py) for the examples; one minute"""
from fractions import Fraction as Q
import itertools,pickle
import numpy as np
c=Q(1,95)
def K(r,h,d,l): return c+Q(d+l+r*h,180)-(c+Q(r,15))*(c+Q(h,15))/(c+Q(108,180)+Q(2,15))
L=[]
for r,h,d in itertools.product(range(-9,10,2),range(-9,10,2),(-6,-2,2)):
    if 2*abs(r+h)>18+d or 2*abs(r-h)>18-d: continue
    # l from all possible sign vectors: p common +, sums of the nine signs are -r and -h
    a,b=(9-r)//2,(9-h)//2
    for p in range(max(0,a+b-9),min(a,b)+1): L.append((r,h,d,9-2*(a+b-2*p)))
def cap(k):
    r,h,d,l=k; a,b,u=K(r,r,18,9),K(h,h,18,9),abs(K(r,h,d,l)); assert a>0 and b>0 and u<min(a,b)
    return min((a+b-2*u)/(a*b-u*u),min(Q(15,2),1/a)+min(Q(15,2),1/b))
V={k:cap(k) for k in L}; m=max(V.values()); s=max(v for k,v in V.items() if max(k[0],k[1])<=3)
print(len(V),'cases, largest bound for v_z+v_w:',m,float(m),'; with r,h<=3:',s,float(s)); assert m<14 and s<13
B=np.array([[1 if (i==0 or i in s) else -1 for i in range(18)] for s in map(set,itertools.combinations(range(1,18),8))]); B=np.r_[B,-B]
n=0; worst=0; rng=np.random.default_rng(1); seen=set()
for T in pickle.load(open('types8.pkl','rb')):
    X=np.array([c for c,k in T for _ in range(k)]).T; N=B[(B@X.T==-2).all(1)]
    for x in N[:2]:
        F=np.r_[X,x[None]]; t=-F.sum(0); assert (abs(t)==1).all() and (F@t==-2).all(); Z=B[(abs(B@F.T)==2).all(1)]
        Y=np.c_[np.ones(9),F]; R=np.diag([170.]+[180.]*18)-7.5*Y.T@Y; H=np.linalg.inv(R+1e7*np.outer(np.r_[0,np.ones(18)],np.r_[0,np.ones(18)]))
        for z,w in Z[rng.integers(0,len(Z),(40,2))]:
            if (z==w).all(): continue
            k=(int(t@z)//2,int(t@w)//2,int(z@w),int((F@z)@(F@w))//4); e=abs(np.r_[1,z]@H@np.r_[1,w]-float(K(*k))); worst=max(worst,e); n+=1; seen|={k}
            if k[2] in(-6,-2,2): assert k in V
print(n,'examples from',len(pickle.load(open('types8.pkl','rb'))),'types; largest error of the formula',f'{worst:.1e}',',',len(seen&set(V)),'of the cases met')
