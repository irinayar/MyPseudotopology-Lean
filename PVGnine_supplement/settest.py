"""Test for a set F of classes of balanced patterns on n sites (exact fractions).
sum w_x w_y (x.y)^2 = n^2/(n-1) + |sum w_x xx^T - (nI-J)/(n-1)|^2, with equality to n^2/(n-1) exactly for boundary laws.
The known laws come from ../PVGeight_supplement/constructions/oddpairs.py."""
import os,random,sys
from fractions import Fraction as F
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','PVGeight_supplement','constructions'))
from oddpairs import odd
def both(X,w,n):
    dot=lambda x,y:sum(a*b for a,b in zip(x,y))
    left=sum(u*v*dot(x,y)**2 for x,u in zip(X,w) for y,v in zip(X,w)); d=F(0)
    for i in range(n):
        for j in range(n): d+=(sum(u*x[i]*x[j] for x,u in zip(X,w))-(F(1) if i==j else F(-1,n-1)))**2
    rows=[sum(u*dot(x,y)**2 for x,u in zip(X,w)) for y in X]
    return left,F(n*n,n-1),d,rows
r=random.Random(29)
for m in (3,5,7,9):
    law,_=odd(m); n=2*m; cl={}
    for x,p in law: x=tuple(int(a) for a in x); x=x if x[0]>0 else tuple(-a for a in x); cl[x]=cl.get(x,0)+p
    X=list(cl); l,c,d,rows=both(X,list(cl.values()),n); assert l==c and d==0 and all(t==c for t in rows) and sum(cl.values())==1
    print(n,'sites: known law with',len(X),'classes, value',l,'= n^2/(n-1), all rows equal')
    for t in range(20):
        k=r.randint(5,29); Y=[]
        for _ in range(k): s=[1]*m+[-1]*m; r.shuffle(s); Y.append(s)
        w=[r.randint(1,9) for _ in Y]; w=[F(a,sum(w)) for a in w]; l,c,d,_=both(Y,w,n); assert l==c+d and d>0
print('80 random sets with random weights: the identity holds')
