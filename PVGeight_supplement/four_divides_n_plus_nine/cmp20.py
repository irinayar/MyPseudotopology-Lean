# compare with the second method on 20 sites: all (graph, sizes) with nu=5 that pass psd and parity, counted by t
import sys; sys.path.insert(0,"."); from collections import Counter
from siz import dist
K=[a for f in ("kd5.txt","ke5.txt") for a in eval(open(f).read()) if a[2]==5]; C=Counter()
def comps(D,v):
    k=len(D); out=[]; m=[0]*k; T=10*v+2
    def rec(i,left,s):
        if i==k:
            if left==0 and all(x==T for x in s): out.append(tuple(m))
            return
        for x in range(1,left-(k-1-i)+1):
            t=[a+x*D[j][i] for j,a in enumerate(s)]
            if any(a>T for a in t): break
            m[i]=x; rec(i+1,left-x,t)
    rec(0,4*v,[0]*k); return out
from cert import one
tot=0
for a in K:
    c,adj,v=a; S=set(tuple(sorted((x if c[i]>0 else -x,i) for i,x in enumerate(m))) and m for m in comps(dist(c,adj),v))
    for m in S: C[sum(x for x,q in zip(m,c) if q>0)//2-v]+=1
    print(len(c),adj,sorted(S)[:3],len(S)) if S else 0
print("graphs",len(K),"structures by t",dict(C))
