# the 26-pattern laws on 16 sites from the doubling theorem: exact check, symmetries, and the test problem for sym.py
import itertools,sys,json
import numpy as np
from fractions import Fraction as F
from collections import Counter
p=11; Q={i*i%p for i in range(1,p)}
R=[[1]*p]+[[(-1 if j==i else (1 if (j-i)%p in Q else -1)) for j in range(p)] for i in range(p)]
H=np.array([[1]+r for r in R]); 
if not (H@H.T==12*np.eye(12)).all():
    R=[[1]*p]+[[(-1 if j==i or (j-i)%p in Q else 1) for j in range(p)] for i in range(p)]; H=np.array([[1]+r for r in R])
assert (H.T@H==12*np.eye(12)).all()
perms=np.array(list(itertools.permutations(range(8))),dtype=np.int8)
planes=[c for c in itertools.combinations(range(8),4) if (c[0]^c[1]^c[2]^c[3])==0]; assert len(planes)==14
base=frozenset(planes); w=1<<np.arange(8)
D0=np.array(sorted(sum(1<<i for i in c) for c in planes))
def img(S): # images of the set S of 8-bit masks under all perms, sorted
    B=((S[:,None]>>np.arange(8))&1)         # S x 8
    return np.sort((B[:,None,:]*(1<<perms.astype(int))[None]).sum(2),axis=0).T   # perm i->perm[i]
ID=img(D0); des=np.unique(ID,axis=0); assert len(des)==30
stab={tuple(d):None for d in des}
C=Counter(); best=(0,None)
for cols in itertools.combinations(range(1,12),8):
    if cols[0]!=1: continue
    U=H[:,cols]; m=np.sort(((U==1)*w).sum(1)); 
    if len(set(m))<12: C["repeated row"]+=1
    I=img(m); g=np.where((I==m).all(1))[0]; gm=np.where((I==np.sort(255-m)).all(1))[0]
    for d in des:
        def pres(idx):
            if len(idx)==0: return 0
            B=((d[:,None]>>np.arange(8))&1); J=np.sort((B[:,None,:]*(1<<perms[idx].astype(int))[None]).sum(2),axis=0).T
            return int((J==d).all(1).sum()), [idx[k] for k in np.where((J==d).all(1))[0]]
        a=pres(g); b=pres(gm); na=a[0] if a else 0; nb=b[0] if b else 0
        C[(na,nb)]+=1
        if na+nb>best[0]: best=(na+nb,(cols,d.tolist(),[perms[k].tolist() for k in a[1]],[perms[k].tolist() for k in (b[1] if b else [])]))
print("(diagonal symmetries, with sign) : number of laws",dict(C)); print("largest",best[0],best[1][0])
cols,d,ga,gb=best[1]; U=H[:,cols]
law=[(tuple(u)+tuple(-u),F(8,15)/12) for u in U]+[((lambda v:v+v)(tuple(1 if (x>>i)&1 else -1 for i in range(8))),F(7,15)/14) for x in d]
assert all(sum(x)==0 for x,_ in law) and len({x for x,_ in law})==26
for i in range(16):
    assert sum(q*x[i] for x,q in law)==0
    for j in range(i): assert sum(q*x[i]*x[j] for x,q in law)==F(-1,15)
print("law exact: 26 patterns, masses",sorted(set(q for _,q in law)))
sw=[i+8 for i in range(8)]+list(range(8))
E16=[]
for g,s in [(g,1) for g in ga]+[(g,-1) for g in gb]:
    h=list(g)+[8+i for i in g]
    E16.append((h,s))
    E16.append(([sw[i] for i in h],-s))
S={x for x,_ in law}
good=[]
for h,s in E16:
    for t in (1,-1):
        im={tuple(t*x[h.index(i)] for i in range(16)) for x in S}
        if im==S: good.append((tuple(h),t))
print("symmetry group order",len(set(good)))
cap=F(16,15*20)
print("cap",cap,"ok",all(q<=cap for _,q in law))
json.dump({"P":[list(h) for h,_ in sorted(set(good))],"s":[t for _,t in sorted(set(good))],"law":[[sum(1<<i for i in range(16) if x[i]>0),str(q)] for x,q in law]},open("ctl16.json","w"))
