# all ways to write 2+2/r as a sum of component weights, r odd >= 7
from fractions import Fraction as F
from math import gcd
def weights(r):
    W=[]
    for t1 in range(3,r+1,2):
        if r%t1: continue
        for p in range(1,t1//2+1):
            q=t1-p
            if gcd(p,q)>1: continue
            for g in range(1,4):
                f=F(g*p*q,t1)
                if f<=2+F(2,r): W.append((f,(g*p,g*q)))
    if r%3==0: W.append((F(4,3),'E6'))
    return sorted(W,key=lambda x:x[0])
res={}
for r in range(7,3002,2):
    W=weights(r); T=2+F(2,r); d={}
    for f,n in W: d.setdefault(f,[]).append(n)
    L=sorted(d); out=[]
    for i,a in enumerate(L):
        if a==T: out.append((a,))
        for j in range(i,len(L)):
            b=L[j]
            if a+b>T: break
            if a+b==T: out.append((a,b))
            c=T-a-b
            if c>=b and c in d: out.append((a,b,c))
    assert not L or 4*L[0]>T
    if out: res[r]=[[ (str(f),d[f]) for f in o] for o in out]; print('r',r,'n',2*r+2,res[r],flush=True)
print('done up to r=3001')
