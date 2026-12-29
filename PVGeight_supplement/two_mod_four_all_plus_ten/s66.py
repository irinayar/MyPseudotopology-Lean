# 66 sites: blocks 21; 9,9,9,9,9 without edges between the parts, 75 classes
from fractions import Fraction as F
import itertools
n=66;e=F(4,64);k=6-2*e;c=[1]*21+[-1]*45;blk=[0]*21+[1+i//9 for i in range(45)]
C=[[76*(a==b)-2+c[a]*c[b]+4*(a!=b and blk[a]==blk[b]) for b in range(n)] for a in range(n)]
Q=[[k*(a==b)-(1-e)+c[a]*c[b]+4*(a!=b and blk[a]==blk[b]) for b in range(n)] for a in range(n)]
assert all(sum(r)==0 for r in C+Q) and C[0][0]==75
A=range(21); sC=sum(C[a][b] for a in A for b in A); sQ=sum(Q[a][b] for a in A for b in A); print("sum C on AxA",sC,"sum Q",sQ,float(sQ),"sum q",Q[0][0])
mn=None
for s in range(-21,22,2):
    for t in itertools.combinations_with_replacement(range(-9,10,2),5):
        if sum(t)==-s:
            d=21-F(s*s,21)+sum(9-F(u*u,9) for u in t)
            if mn is None or d<mn[0]: mn=(d,s,t)
print("least D",mn,float(mn[0]),"bound",float((k-4)/mn[0]*sC),"with 32/9:",(k-4)*F(9,32),float((k-4)*F(9,32)*sC),"<",float(sQ))
