# exact certificates for the last step.  For a graph with its nu:
# (N) no sign vector is orthogonal to the null space of G; or
# (F) an integer symmetric C with x'Cx>=0 for all allowed sign vectors x and <C,G> < 0; or
# (C) events "x_i=s x_j=s' x_k" with exact weight w>0 contain more than w, so at least floor(w)+1 patterns; rational multipliers y>=0 with
#     sum of y over the events containing x at most 1 for every x: then at least sum y*(floor(w)+1) patterns are in X.  If this is more than 2nu+6, no law.
import sys,numpy as np; sys.path.insert(0,"."); from itertools import combinations; from collections import Counter,defaultdict
from fractions import Fraction as F; from math import floor,ceil; from multiprocessing import Pool
from scipy.optimize import linprog
from fina import pats
def one(a):
    c,adj,v=a; k=len(adj); G,Y,rk=pats(c,adj,v); N=len(Y)      # G is nu*G, integers
    if N==0: return "N",None
    ij=[(i,j) for i in range(k) for j in range(i,k)]; A=np.array([Y[:,i]*Y[:,j] for i,j in ij]).T; h=np.array([int(G[i,j]) for i,j in ij])
    r=linprog(h.astype(float),A_ub=-A.astype(float),b_ub=np.zeros(N),bounds=(-1,1),method="highs")
    if r.status==0 and r.fun<-1e-6:
        for q in (1,2,3,4,5,6,8,10,12,20,24,30,60,120,360,1000,10**4,10**5):
            C=np.rint(r.x*q).astype(np.int64)
            # small repair by the diagonal: every x has the same diagonal term
            lo=int((A@C).min())
            if lo<0: C[0]+=-lo; lo=0
            if (A@C).min()>=0 and int(C@h)<0: return "F",(q,int(C@h))
        return "F not exact",r.fun
    al=2*v+6; E=[];need=[]
    for i,j,l in combinations(range(k),3):
        for s,u in ((1,1),(1,-1),(-1,1),(-1,-1)):
            w=F(int(G[0,0]+s*G[i,j]+u*G[i,l]+s*u*G[j,l]),4*v)     # weight of x_i=s x_j=u x_l
            if w>0: E.append((Y[:,i]==s*Y[:,j])&(Y[:,i]==u*Y[:,l])); need.append(floor(w)+1)
    E=np.array(E).astype(np.int64); need=np.array(need)
    r=linprog(-need.astype(float),A_ub=E.T.astype(float),b_ub=np.ones(N),bounds=(0,None),method="highs")
    best=0
    for q in (12,60,120,2520,10**5):
        y=np.maximum(np.floor(r.x*q+1e-7),0).astype(np.int64); assert (y>=0).all(); m=int((E.T@y).max()); 
        if m==0: continue
        b=F(int(y@need),max(m,1)); best=max(best,b)
    return ("C" if best>al else "OPEN"),(str(best),al,-r.fun)
if __name__=="__main__":
    K=eval(open(sys.argv[1]).read()); C=defaultdict(Counter); O=[]; m=defaultdict(list)
    with Pool(int(sys.argv[2])) as p:
        for a,(s,x) in zip(K,p.imap(one,K)):
            C[a[2]][s]+=1
            if s=="C": m[a[2]].append(F(x[0]))
            if s not in "NFC": O.append((a,s,x)); print(s,x,a,flush=True)
    for v in sorted(C): print("n",4*v,"structures",sum(C[v].values()),dict(C[v]),"least count bound",min(m[v]) if m[v] else "-","allowed",2*v+6)
    print("open",len(O))
