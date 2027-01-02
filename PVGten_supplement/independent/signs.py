# Which of the 19 representatives does the change of all signs (complement of every block) give?
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import json
from itertools import combinations
import classify as C
V=list(combinations(range(10),5)); MASK=[sum(1<<i for i in v) for v in V]
def act(p,B): return frozenset(sum(1<<p[i] for i in range(10) if b>>i&1) for b in B)
def findp(B1,B2):
    S2=frozenset(B2); B1=list(B1)
    if not C.iso(B1,list(B2)): return None
    perm=[-1]*10; used=set()
    def ext(k):
        if k==10: return act(perm,B1)==S2
        for c in range(10):
            if c in used: continue
            perm[k]=c; used.add(c); m=(1<<(k+1))-1
            if all(sum(1<<perm[t] for t in range(k+1) if b>>t&1) in S2 for b in B1 if b&~m==0) and ext(k+1): return True
            used.discard(c)
        perm[k]=-1; return False
    return list(perm) if ext(0) else None
reps0=json.load(open('classes_out.json'))['perm']['reps']
R=[frozenset(MASK[x] for x in r) for r in reps0]
R.append(frozenset(1023^b for b in R[5])); R.append(frozenset(1023^b for b in R[9]))
L=[]
for i in range(19):
    Cm=frozenset(1023^b for b in R[i])
    js=[j for j in range(19) if findp(Cm,R[j]) is not None]
    assert len(js)==1; L.append(js[0]+1)
print('complement of class i (1-based) is class',L)
print('closed under the change of all signs:',sorted(L)==list(range(1,20)))
