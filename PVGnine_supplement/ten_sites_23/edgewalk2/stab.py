# Check of ChatGPT Hourly012200 R06: automorphism group orders of the 17 permutation classes of the first walk
# (classes_out.json 'perm' reps) by exhaustive backtracking over site permutations (counting all, not stopping),
# orbit sizes 10!/h, and whether the family of 17 classes is closed under the change of all signs.
import json,sys,math
sys.path.insert(0,'.')
import classify as C
from itertools import combinations
def auts(B):
    S=set(B); n=10
    pd=[[sum(1 for b in B if (b>>i)&1 and (b>>j)&1) for j in range(n)] for i in range(n)]
    deg=[pd[i][i] for i in range(n)]
    p=[-1]*n; used=[False]*n; cnt=[0]
    def rec(k):
        if k==n:
            if all(sum(1<<p[i] for i in range(n) if (b>>i)&1) in S for b in B): cnt[0]+=1
            return
        for c in range(n):
            if used[c] or deg[c]!=deg[k]: continue
            if any(pd[k][j]!=pd[c][p[j]] for j in range(k)): continue
            m=(1<<(k+1))-1; p[k]=c
            if all(sum(1<<p[t] for t in range(k+1) if (b>>t)&1) in S for b in B if b&~m==0 and (b>>k)&1):
                used[c]=True; rec(k+1); used[c]=False
        p[k]=-1
    rec(0); return cnt[0]
reps=json.load(open('classes_out.json'))['perm']['reps']
M=[C.masks(r) for r in reps]
H=[auts(m) for m in M]
orb=[math.factorial(10)//h for h in H]
print('automorphism orders',H)
print('orbit sizes',orb,'total',sum(orb))
from collections import Counter
print('order histogram',sorted(Counter(H).items()))
# sign closure: is the complement of each class permutation-equivalent to one of the 17?
part=[]
for k,m in enumerate(M):
    cm=C.comp(m)
    js=[j for j,r in enumerate(M) if C.invariant(cm)==C.invariant(r) and C.iso(cm,r)]
    part.append(js)
print('complement partner among the 17 (perm classes):',part)
print('classes whose complement is NOT among the 17:',[k for k,js in enumerate(part) if not js])
