# (1) the combinatorial list for D<E, D+E even, n=2(D+E)+6>=22, brute force; (2) exact test vectors for each left-over
from fractions import Fraction as F
import sympy as sp
L=[]
for D in range(1,120):
  for E in range(D+2,400,2):
    n=2*(D+E)+6
    if n<22: continue
    for j in range((2*D+3)//E+1):
      be=2*D+3-j*E
      if D==1:
        if be==0: L.append((n,D,E,j,2*E+3,0,0,0))
        continue
      if (be*(E-1))%(D-1): continue
      s=be*(E-1)//(D-1)                      # lambda+alpha
      for i in range((2*E+3)//D+1):
        # i D + lam(D-1)+al = 2E+3, lam+al=s
        r=2*E+3-i*D-s                         # = lam(D-2)
        if D==2:
          if r==0: L.append((n,D,E,j,i,s,0,be))
          continue
        if r<0 or r%(D-2): continue
        lam=r//(D-2); al=s-lam
        if al<0 or (al>0 and be<D-1): continue
        # b's: k(D-1)+l=E-1, l<=al
        ks=[k for k in range(E) if 0<=E-1-k*(D-1)<=al]
        if be and not ks: continue
        if be and not (min(ks)*be<=lam<=max(ks)*be): continue
        L.append((n,D,E,j,i,lam,al,be))
def mat(n,D,E,j,i,lam,al,be):
    # quotient on the groups: A isolated blocks, A leaves, A nonleaf singles, B isolated blocks, B singles; entries = block sums of Q
    e=F(4,n-2);k=6-2*e
    size=[i*D,lam*(D-1),al,j*E,be];c=[1,1,1,-1,-1]
    U=[[0]*5 for _ in range(5)]
    U[0][0]=i*D*(D-1);U[1][1]=lam*(D-1)*(D-2);U[3][3]=j*E*(E-1)
    U[1][4]=U[4][1]=lam*(D-1); U[2][4]=U[4][2]=al*(D-1)
    M=sp.zeros(5,5)
    for x in range(5):
        for y in range(5):
            v=(k*size[x] if x==y else 0)+(c[x]*c[y]-(1-e))*size[x]*size[y]+4*U[x][y]
            M[x,y]=sp.Rational(v.numerator,v.denominator) if isinstance(v,F) else sp.Integer(v)
    keep=[x for x in range(5) if size[x]]
    return M.extract(keep,keep),keep,size
for t in L:
    M,keep,size=mat(*t)
    import numpy as np
    d=np.array([size[x] for x in keep],float); A=np.array(M.tolist(),float)/np.sqrt(np.outer(d,d)); w,V=np.linalg.eigh(A)
    v=V[:,0]/np.sqrt(d); v=v/abs(v).max(); print("n,D,E,j,i,lam,al,be",t,"min",round(w[0],4),"vec",dict(zip([["A iso","A leaf","A single","B iso","B single"][x] for x in keep],v.round(3))))
