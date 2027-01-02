# Sample edges of all lengths from the 11 classes of 18-pattern vertex laws on 10 sites.
# For a vertex law with support T the edges correspond to the minimal positive circuits P of the images of a_x,
# x not in T, in R^45/span(a_T). These are the vertices of the polytope {lam>=0, sum lam=1,
# sum lam_x a_x in span(a_T)}. A random linear objective, solved by the dual simplex method (a basic
# solution), gives such a vertex. Each P found is then checked exactly (one relation on T u P, positive on P),
# the edge is walked exactly to its other end, and the end is classified: support size, and for 18 patterns its
# class among the 11 (classify.iso, up to permutations and signs), else new.
import json,sys,random
sys.path.insert(0,'.')
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
import ends as E
import classify as C
NLP=int(sys.argv[1]) if len(sys.argv)>1 else 120
reps=json.load(open('T18.json'))+json.load(open('T18new.json'))
M=[C.masks(r) for r in reps]; INV=[C.invariant(m) for m in M]
Af=np.array(E.A,dtype=float)
def find(e):
    m=C.masks(e); cm=C.comp(m); im=C.invariant(m); ic=C.invariant(cm)
    for k,r in enumerate(M):
        if len(r)!=len(m): continue
        if (im==INV[k] and C.iso(m,r)) or (ic==INV[k] and C.iso(cm,r)): return k
    return -1
def endpoint(T,P):
    S=list(T)+list(P); n=len(S)
    rels=E.rank_rel([[r[x] for r in E.A] for x in S])
    if len(rels)!=1: return None
    d=rels[0]
    if d[-1]<0: d=[-x for x in d]
    if not all(x>0 for x in d[18:]): return None
    w=E.law(T)+[F(0)]*len(P)
    t=min(-w[i]/d[i] for i in range(n) if d[i]<0)
    u=[w[i]+t*d[i] for i in range(n)]; assert min(u)>=0
    for r in E.A: assert sum(r[S[i]]*u[i] for i in range(n))==F(2,9)
    return sorted(S[i] for i in range(n) if u[i]!=0)
out=[]
for k,T in enumerate(reps):
    rng=np.random.default_rng(4100+k)
    X=[x for x in range(252) if x not in T]
    Aeq=np.vstack([np.hstack([Af[:,X],Af[:,T]]),np.hstack([np.ones(len(X)),np.zeros(18)])])
    beq=np.r_[np.zeros(45),1.0]
    bounds=[(0,None)]*len(X)+[(None,None)]*18
    seen={}
    for it in range(NLP):
        c=np.r_[rng.standard_normal(len(X)),np.zeros(18)]
        r=linprog(c,A_eq=Aeq,b_eq=beq,bounds=bounds,method='highs-ds')
        if r.status!=0: continue
        P=tuple(sorted(X[i] for i in range(len(X)) if r.x[i]>1e-9))
        if P in seen: continue
        e=endpoint(T,P)
        if e is None: seen[P]=None; continue
        j=find(e) if len(e)==18 else -1
        if j<0 and len(e)==18:
            reps.append(e); M.append(C.masks(e)); INV.append(C.invariant(M[-1])); j=len(reps)-1
            print('  NEW 18-class',j,flush=True)
        seen[P]=(len(P),len(e),j)
        out.append({'from':k,'P':list(P),'end':e,'end_class':j})
    good=[v for v in seen.values() if v]
    from collections import Counter
    print('class',k,'distinct circuits',len(good),'circuit sizes',sorted(Counter(v[0] for v in good).items()),
          'end sizes',sorted(Counter(v[1] for v in good).items()),'18-end classes',sorted(Counter(v[2] for v in good if v[1]==18).items()),
          'rejected',sum(1 for v in seen.values() if v is None),flush=True)
json.dump({'edges':out,'reps':reps},open('longedges_out.json','w'))
print('done, classes of 18-pattern vertex laws now',len(reps),flush=True)
