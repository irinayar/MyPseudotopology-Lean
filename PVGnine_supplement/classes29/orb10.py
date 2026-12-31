"""canonical form of the sets of ten classes in five splits under site permutations keeping A and the four triples"""
import numpy as np,itertools,pickle,sys
from filt8 import *
from collections import defaultdict
SP=[(0,)+c for c in itertools.combinations(range(1,6),2)]; av=np.array([[1 if i in s else -1 for i in range(6)] for s in SP]); ix={tuple(a):(k,1) for k,a in enumerate(av)}; ix.update({tuple(-a):(k,-1) for k,a in enumerate(av)})
PE=list(itertools.permutations(range(6))); act={}
for g in PE: act[g]=[ix[tuple(a[list(g)])] for a in av]
SETS={}
def reps(K):
    """K: tuple of five split numbers -> canonical image and all group elements giving it"""
    if K not in SETS:
        im={g:tuple(sorted(act[g][k][0] for k in K)) for g in PE}; m=min(im.values()); SETS[K]=(m,[g for g in PE if im[g]==m])
    return SETS[K]
def canon(X):
    X=X.astype(int); n=len(X)//2; k=[ix[tuple(x[:6])] for x in X]; sp=[a[0] for a in k]; Yy=np.array([x[6:]*a[1] for x,a in zip(X,k)]); K=tuple(sp[::2]); m,G=reps(K); best=None; w=1<<np.arange(2*n)
    sw=np.array(list(itertools.product((0,1),repeat=n)))
    done=set()
    for g in G:
        q=[act[g][p] for p in K]; o=sorted(range(n),key=lambda r:q[r][0]); sg=tuple((r,q[r][1]) for r in o)
        if sg in done: continue
        done.add(sg); Z=np.array([[Yy[2*r]*e,Yy[2*r+1]*e] for r,e in sg]) # n x 2 x 12
        r=np.array([[2*j+(s[j]^e) for j in range(n) for e in (0,1)] for s in sw]); b=(Z.reshape(2*n,12)<0)[r]; c=(b*w[None,:,None]).sum(1).reshape(-1,4,3); c=np.sort(c,2); t=(c[:,:,0]<<40)|(c[:,:,1]<<20)|c[:,:,2]; t=np.sort(t,1); f=min(map(tuple,t.tolist())); best=f if best is None or f<best else best
    return m,best
