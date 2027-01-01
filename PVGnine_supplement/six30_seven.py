# Control of the proof by hand for k = 7 in the theorem on laws with 30 classes and a symmetry of order 3.
# Exact arithmetic only.  Part 1: possible values of W.  Part 2: all cases of the proof without its shortcuts.
from fractions import Fraction as Q
from itertools import product, combinations, combinations_with_replacement as cwr
E=[tuple(1 if j in c else -1 for j in range(6)) for c in combinations(range(6),3) if 0 in c]
val={t:set() for t in range(2,7)}; tot=set()
for s in product((-3,-1,1,3),repeat=6):
    if sum(s): continue
    t=sum(abs(a)==1 for a in s)
    if t<2: continue
    w=[Q(sum(a*b for a,b in zip(e,s))**2-4,32) for e in E]
    val[t]|=set(w); tot.add((t,sum(w)))
print('values of W for t not constant cycles:',{t:sorted(map(int,v)) for t,v in val.items()})
assert all(x==1+3*(6-t) for t,x in tot)
cap={2:Q(90,19),3:Q(6),4:Q(8),5:Q(8),6:Q(20,3)}
types=[p for p in cwr(range(2,7),7) if sum(t*cap[t] for t in p)>=270]
print('types with sum t*cap >= 270:',len(types),'most frequent t<=4:',max(sum(t<=4 for t in p) for p in types),'smallest t:',min(map(min,types)))
low={t:min((270-sum(u*cap[u] for i,u in enumerate(p) if i!=j))/t for p in types for j,u in enumerate(p) if u==t) for t in (4,5,6)}
print('lower bounds for v:',{t:str(x) for t,x in low.items()})
# for every type: how often can the six cycles be covered?  sum over a cycle = mu
ok=[]
for p in types:
    c=[6-t for t in p if t<6]
    if not c: ok.append((p,'mu=0')); continue
    if sum(c)<6: continue                      # mu>0: every cycle is covered
    assert sum(c)<12                           # so one cycle is covered once, mu<=8 < 2*6
    if sum(c)==6: ok.append((p,'once'))
print(ok)
# the last equation, by intervals
def iv(a,mu,parts): return [(a-1)*mu[0 if a>=1 else 1]+sum(x[0] for x in parts),(a-1)*mu[1 if a>=1 else 0]+sum(x[1] for x in parts)]
A=(Q(23,3),Q(8)); w=(Q(5),Q(20,3)); B=(Q(95,12),Q(8)); u=(Q(13)-Q(20,3),Q(20,3))
for a in range(0,7):
    for P in ([],[w]): lo,hi=iv(a,A,P); assert not lo<=15<=hi; print('A',a,len(P),lo,hi)
for a in range(0,8):
    for P in ([],[u],[(Q(13),Q(40,3))]): lo,hi=iv(a,B,P); assert not lo<=15<=hi; print('B',a,len(P),lo,hi)
m=min(n for n in range(8) if n*Q(20,3)>=15),min(n for n in range(9) if n*Q(20,3)>=30); print('mu=0: needs',m); assert sum(m)>7
print('no case left')
