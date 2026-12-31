"""Test of the arithmetic in Checker.cert of classes.py: contradictions with very large multipliers must not be accepted by an overflow, and a true contradiction must be accepted.
Event 5 closes the first node with a combination of the conditions sum v = 80 (multiplier l0) and sum v = 45 over the rows that are negative at the special site j (multipliers l1..l4)."""
import numpy as np, classes as c
def test(t,l):
    K=c.Checker(t); c.EB[0]=(5,0,len(l)); 
    c.CB[:len(l)]=0
    for i,x in enumerate(l): c.CB[i,0]=1 if i==0 else 2; c.CB[i,2]=x&((1<<31)-1); c.CB[i,3]=x>>31; c.CB[i,4]=max(i-1,0)
    P=np.zeros((1,12),np.int64); L=np.zeros(1,int); K.cert(1,len(l),P,L)
    g=[[1]*12]+[[(a>>j)&1 for a in t] for j in range(4)]        # exact value with Python integers
    A=[sum(x*g[i][r] for i,x in enumerate(l)) for r in range(12)]; B=sum(x*(80 if i==0 else 45) for i,x in enumerate(l)); return not K.err,8*sum(min(0,a) for a in A)>B
q=30000000000000000; two=[16+m for m in (3,5,6,9,10,12) for _ in (0,1)]; bad=0
print('oversized false contradiction: accepted, true =',test(c.SPECIAL,[9*q,-16*q,0,0,0])); print('true contradiction: accepted, true =',test(two,[2,-1,-1,-1,-1]))
rng=np.random.default_rng(1); n=[0,0]
for k in range(4000):
    m=10**int(rng.integers(1,14)); t=two if k%2 else c.SPECIAL; l=[int(x) for x in rng.integers(-m,m+1,5)]
    if k%4==1: s=abs(l[0])%(m//6+1)+1; l=[2*s]+[-s]*4; l[1]+=int(rng.integers(-1,2))
    a,b=test(t,l); assert a==b,(l,a,b); n[b]+=1
print('random combinations with multipliers up to 10^13: the check agrees with Python integers; false',n[0],' true',n[1])
