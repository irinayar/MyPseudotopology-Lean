# The exchange graph on all 21 laws with 18 patterns on 10 sites (the 2-(10,5,4) designs without repeated blocks).
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import json
from itertools import combinations
import classify as C
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'xch.py'),encoding='utf-8').read()
src=src.split("reps0=json.load")[0]          # reuse only the function definitions of xch.py
exec(src)
reps0=json.load(open('classes_out.json'))['perm']['reps']
R=[frozenset(MASK[x] for x in r) for r in reps0]
R.append(frozenset(1023^b for b in R[5])); R.append(frozenset(1023^b for b in R[9]))
A=[frozenset(B) for B in json.load(open('all21.json'))]
for B in A:
    cnt=[0]*45
    for b in B:
        for p in PV[b]: cnt[p]+=1
    assert len(B)==18 and set(cnt)=={4} and all(bin(b).count('1')==5 for b in B)
match=[[j for j in range(19) if findp(B,R[j]) is not None] for B in A]
print('matches of the 21 laws among the 19 representatives:',match)
assert sorted(m[0] for m in match if m)==list(range(19))
new=[A[i] for i,m in enumerate(match) if not m]
print('laws outside the exchange family:',len(new))
R2=R+new
for k,B in enumerate(new):
    hB=len(auts(B)); E=exchanges(B)
    print('new class',20+k,': symmetries',hB,' exchanges',len(E),' blocks',sorted(MASK.index(b) for b in B))
    cm=frozenset(1023^b for b in B); print('   its complement is class',[j+1 for j in range(21) if findp(cm,R2[j]) is not None])
    for Q,Rn in E:
        N=(B-frozenset(Q))|frozenset(Rn); print('   neighbour class',[j+1 for j in range(21) if findp(N,R2[j]) is not None])
