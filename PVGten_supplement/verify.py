from pathlib import Path
import zipfile,json,itertools as it,numpy as np,math,collections
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ
B=list(it.combinations(range(10),5));H=list(it.combinations(range(10),2))
V=np.array([[int(i in b and j in b) for i,j in H] for b in B],dtype=np.int64)
def rank(U):
 a=V[list(U)].copy();r=0
 for j in range(45):
  k=np.flatnonzero(a[r:,j])
  if not len(k):continue
  i=k[0]+r;a[[i,r]]=a[[r,i]]
  a[r+1:]=(a[r+1:]*a[r,j]-a[r+1:,j,None]*a[r])%1009;r+=1
 return r
def check(T):
 assert len(T)==len(set(T))==18 and (V[list(T)].sum(0)==4).all() and rank(T)==18
def sig(T):
 return [collections.Counter(sum(set(s)<=set(B[x]) for x in T) for s in it.combinations(range(10),3) if i in s) for i in range(10)]
def key(T):
 return sorted(tuple(sorted(v.items())) for v in sig(T))
def maps(T,U):
 a,b=sig(T),sig(U);g=[{*B[x]} for x in T];h=[{*B[x]} for x in U]
 order=sorted(range(10),key=lambda i:a.count(a[i]))
 def rec(k,r):
  if k==10:
   found.append(tuple(r[order.index(i)] for i in range(10)));return 1
  i=order[k];p=collections.Counter(tuple(int(j in v) for j in order[:k+1]) for v in g)
  tot=0
  for j in range(10):
   if j in r or a[i]!=b[j]:continue
   q=r+[j]
   if p==collections.Counter(tuple(int(l in v) for l in q) for v in h):tot+=rec(k+1,q)
  return tot
 return rec(0,[])
def rev(T):return sorted(251-x for x in T)
def classify(t,L):
 a=key(t)
 for i,b in enumerate(L):
  if a==key(b) and maps(t,b):return i
 return -1
def trades(t):
 masks=[sum(1<<(3*i) for i,w in enumerate(r) if w) for r in V]
 pool=set(range(252))-set(t)
 pair={masks[i]+masks[j]:(i,j) for i,j in it.combinations(sorted(pool),2)}
 assert len(pair)==math.comb(234,2)
 ones=sum(1<<(3*i) for i in range(45))
 for f in it.combinations(t,4):
  goal=sum(masks[x] for x in f)
  allowed=(goal|(goal>>1)|(goal>>2))&ones
  elig=[i for i in pool if masks[i]&allowed==masks[i]]
  for i,j in it.combinations(sorted(elig),2):
   a,b=pair.get(goal-masks[i]-masks[j],(-1,-1))
   if j<a:yield tuple(sorted(set(t)-set(f)|{i,j,a,b}))

C,M,h,L=json.loads(Path('graph.json').read_text())
assert len(C)==19 and len(h)==19
for i,t in enumerate(C):
 check(t)
 found=[]
 assert classify(t,C)==i and maps(t,t)==h[i]
 assert classify(rev(t),C)==L[i]
 assert L[L[i]]==i
 assert sum(M[i])==len(set(trades(t)))
assert all(L[i]<17 for i in range(17) if i not in (5,9))
assert sum(math.factorial(10)//x for x in h)==25880400
assert sum(sum(row)*(math.factorial(10)//x) for x,row in zip(h,M))==2*140162400
Id=tuple(range(10))
def mul(a,b):return tuple(a[i] for i in b)
def inv(a):return tuple(a.index(i) for i in range(10))
def size(S):
 S=set(S)-{Id}
 if not S:return []
 x=next(i for i in range(10) if any(p[i]!=i for p in S))
 r={x:Id};q=[x]
 for y in q:
  for g in S:
   if g[y] not in r:r[g[y]]=mul(g,r[y]);q.append(g[y])
 H={mul(inv(r[g[y]]),mul(g,r[y])) for y in r for g in S}
 return [len(r)]+size(H)
for root in [0,3]:
 f={root:Id};queue=[root];gens=set()
 for j in queue:
  row=[0]*19
  for u in trades(C[j]):
   check(u);assert rank(set(C[j])|set(u))==21
   found=[];i=classify(list(u),C);assert i>=0
   row[i]+=1;found=[];assert maps(C[i],u)==h[i]
   for p in found:
    assert {tuple(sorted(p[x] for x in B[b])) for b in C[i]}=={B[b] for b in u}
    a=mul(f[j],p)
    if i not in f:f[i]=a;queue.append(i)
    gens.add(mul(a,inv(f[i])))
  assert row==M[j]
 assert sorted(queue)==(list(range(3)) if root==0 else list(range(3,19)))
 # include transported vertex groups
 for i,a in f.items():
  found=[];assert maps(C[i],C[i])==h[i]
  for p in found:gens.add(mul(a,mul(p,inv(a))))
 orbit=size(gens);m=math.prod(orbit)
 from sympy.combinatorics import Permutation,PermutationGroup
 assert PermutationGroup([Permutation(list(p)) for p in gens]).order()==m
 Path('generators%d.json'%root).write_text(json.dumps(sorted(gens)))
 print(root,len(f),len(gens),orbit,m,math.factorial(10)//m,sum(m//h[i] for i in f),sum(m//h[i]*sum(M[i]) for i in f)//2,flush=True)


V0=[tuple(sorted(C[0]))];seen=set(V0)
for t in V0:
 a=list(trades(t));assert len(a)==12
 for y in a:
  if y not in seen:seen.add(y);V0.append(y)
 assert len(V0)<=60
print('direct BFS',len(V0))
assert len(V0)==60
