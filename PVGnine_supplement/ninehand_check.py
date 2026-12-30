"""Check, not used in the proof: the identities in the hand proof that at most nine patterns have a probability above 3/68, for
the 70 matrices F of tenpat.py (ten balanced rows, pairwise products -2, sum 0).  Run designs.py first (it writes designs.npy)."""
from fractions import Fraction as Q
import itertools
import numpy as np
from tenpat import S,V,cols,inv,signs
R={}
for s in S: R.setdefault(inv(cols(s)),s)
F=[(V[cols(s)]*np.array(e)[:,None]).T.astype(int) for s in R.values() for e in signs(cols(s))]
I=np.eye(18,dtype=int); J=np.ones((18,18),int); B=np.array([[1 if i in t else -1 for i in range(18)] for t in map(set,itertools.combinations(range(18),9))])
neg=0; mn=99
for X in F:
    G=X.T@X; assert (X@X.T==20*np.eye(10,dtype=int)-2).all() and not X.sum(0).any() and (G@G==20*G).all()
    assert all(sorted(abs(r))==[2]*16+[6,10] for r in G)
    # inverse of 180I-7.5G on the vectors with sum 0
    assert ((360*I-15*G)@(4*I+G)==1440*I).all()
    z=B[(abs(B@X.T)==2).all(1)]; s=z@X.T//2; assert not s.sum(1).any(); c=z@z.T+s@s.T; assert not (c%4).any()
    b=min(abs(Q(1,95)+Q(int(t),180)) for t in np.unique(c)); assert b>=Q(1,95)
    H=(abs(G)==6).astype(int); A=((G>0)&(I==0)).astype(int); assert (H@H==I).all()
    if (G[H==1]==-6).all():
        neg+=1; assert (A.sum(1)==7).all() and (G==12*I-2*J+4*A-4*H).all()
        E2=X@(I+H)@X.T; w=np.linalg.eigvalsh(E2/2); mn=min(mn,w[-2])
    else: assert sorted(set(A[(G*H).sum(1)==6].sum(1)))==[5]
print(len(F),'matrices;',neg,'with all special entries -6; for these the second eigenvalue of FEF^T is at least',round(mn,3))
assert mn>=4-1e-9
d=Q(142,855); assert 1/Q(95)+Q(28,180)==d and 2/(d+Q(1,95))==Q(1710,151)<Q(58,5) and 1/d<Q(61,10)
for g in (2,6,-2,-6):
    e,f=(10+g)//4,(10-g)//4; a,b=40-8*e,45-8*f; k=lambda m:int(m/Q(58,10))+1; print('g',g,'rest',a,b,'others',k(a),k(b),'all',e+k(a),f+k(b)); assert e+k(a)+f+k(b)==14
