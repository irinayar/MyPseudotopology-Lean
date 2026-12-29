# n=20, 27 patterns: units.  part sizes 10+10; r matched pairs m+m'=4, unmatched blocks of size 4.
from itertools import product, combinations_with_replacement as cwr
import numpy as np
from scipy.optimize import linprog
v=5;t=1/(2*v)
for r in range(0,6):
  for ua in range(0,3):
    for ub in range(0,3):
      if r+ua+ub!=5: continue
      sa=10-4*ua; sb=10-4*ub
      for m in cwr((1,2,3),r):
        if sum(m)!=sa or sum(4-x for x in m)!=sb: continue
        A=list(m)+[4]*ua; B=[4-x for x in m]+[4]*ub; a=len(A);b=len(B);N=a+b
        G=np.full((N,N),t)
        for i in range(N): G[i,i]+=2
        for i in range(a):
          for j in range(b):
            c=-1 if (i==j and i<r) else 1
            G[i,a+j]-=c;G[a+j,i]-=c
        sz=A+B
        ys=[y for y in product((1,-1),repeat=N) if y[0]==1 and sum(p*q for p,q in zip(sz,y))==0]
        if not ys: print(r,ua,ub,sz,"no balanced vector");continue
        rows=[];rhs=[]
        for i in range(N):
          for j in range(i,N): rows.append([y[i]*y[j] for y in ys]);rhs.append(2*G[i,j])
        res=linprog(np.zeros(len(ys)),A_eq=np.array(rows),b_eq=rhs,method="highs")
        print(r,ua,ub,sz,len(ys),"mineig %.4f"%np.linalg.eigvalsh(G)[0],res.status,res.message[:40], None if res.x is None else np.round(res.x,3))
