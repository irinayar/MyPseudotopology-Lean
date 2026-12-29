# every graph fixes nu.  exact: solve the size equations, read nu; keep integer nu>=v0, exact psd and parity test at this nu
import sys; sys.path.insert(0,"."); from collections import Counter; from multiprocessing import Pool
from siz import family
from g1 import psd,mat
from g4 import parity
from fractions import Fraction as F
def work(line):
    c,adj=eval(line); n=len(adj); R,p=family(c,adj)
    if n+2 in p: return "equations inconsistent",None
    if n+1 not in p: return "NU NOT FIXED",line
    r=R[p.index(n+1)]
    if any(r[j]!=0 for j in range(n+2) if j!=n+1): return "NU NOT FIXED",line
    v=-r[n+2]
    if v.denominator!=1: return "nu not an integer",v
    if v<V0: return "nu too small",v
    v=int(v)
    if not psd(mat(adj,c,v)): return "not psd",v
    if not parity(adj,c,v): return "parity test",v
    return "left",(c,adj,v)
def init(v): global V0; V0=v
if __name__=="__main__":
    L=open(sys.argv[1]).read().split("\n"); L=[x for x in L if x]; v0=int(sys.argv[2]); C=Counter(); K=[]; nus=Counter()
    with Pool(int(sys.argv[3]),init,(v0,)) as p:
        for s,x in p.imap_unordered(work,L,chunksize=50):
            C[s]+=1
            if s=="left": K.append(x); nus[x[2]]+=1
            elif s=="NU NOT FIXED": print(s,x,flush=True)
            elif x is not None and x!=None: nus[(s,str(x))]+=1
    print(len(L),dict(C)); print(sorted(nus.items(),key=str)); open(sys.argv[4],"w").write(repr(K))
