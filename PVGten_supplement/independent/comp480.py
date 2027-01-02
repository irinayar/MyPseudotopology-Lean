# The component of T20 in the exchange graph (laws with 18 patterns on 10 sites, exchanges of 4 blocks).
# Checks ChatGPT Hourly020113 R11 (spectrum) and R12 (distances, opposite sign law).
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import json
from collections import deque, Counter
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'xch.py'),encoding='utf-8').read()
exec(src.split("reps0=json.load")[0])
import numpy as np, sympy as sp
A=[frozenset(B) for B in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'all21.json')))]
T20=A[0]
idx={T20:0}; V=[T20]; adj=[]
q=deque([T20])
while q:
    B=q.popleft(); nb=[]
    for Q,Rn in exchanges(B):
        N=(B-frozenset(Q))|frozenset(Rn)
        if N not in idx: idx[N]=len(V); V.append(N); q.append(N)
        nb.append(idx[N])
    adj.append(nb)
n=len(V); print('vertices',n,'degrees',Counter(len(a) for a in adj),'edges',sum(len(a) for a in adj)//2)
# opposite sign law
opp=[idx.get(frozenset(1023^b for b in B)) for B in V]
print('opposite inside component:',all(o is not None for o in opp))
def bfs(s):
    d=[-1]*n; d[s]=0; dq=deque([s])
    while dq:
        u=dq.popleft()
        for w in adj[u]:
            if d[w]<0: d[w]=d[u]+1; dq.append(w)
    return d
spheres=set(); oppd=set(); far=set()
for s in range(n):
    d=bfs(s); c=Counter(d); spheres.add(tuple(c[k] for k in range(max(d)+1))); oppd.add(d[opp[s]]); far.add(c[max(d)])
print('sphere sizes from each root:',spheres,' distance to the opposite:',oppd,' farthest count:',far)
Aj=sp.zeros(n,n)
for u in range(n):
    for w in adj[u]: Aj[u,w]=1
x=sp.symbols('x')
M=np.zeros((n,n),dtype=np.int64)
for u in range(n):
    for w in adj[u]: M[u,w]=1
ev=np.linalg.eigvalsh(M.astype(float))
print('numerical eigenvalues (rounded 6) with multiplicity:',sorted(Counter(np.round(ev,6)).items()))
# exact minimal-polynomial check modulo three primes: p(A) = 0 with the 21 roots of the report
lin=[-4,-2,-1,0,2,3,4,7,8]; quad=[(-7,-4),(-7,4),(-7,8),(2,-6),(2,-4),(2,-2)]   # x^2+bx+c
P=sp.Integer(1)
for r in lin: P*=(x-r)
for b,c in quad: P*=(x**2+b*x+c)
co=[int(a) for a in sp.Poly(sp.expand(P),x).all_coeffs()]
print('degree of the product',len(co)-1)
for pr in (1000003,998244353//1000+7,999983):
    R=np.zeros((n,n),dtype=np.int64)
    for a in co:
        R=(R@M)%pr; R[np.diag_indices(n)]=(R[np.diag_indices(n)]+a)%pr
    print('p(A) mod',pr,'is zero:',not R.any())
# no proper factor annihilates A: drop each factor in turn
fac=[x-r for r in lin]+[x**2+b*x+c for b,c in quad]
pr=1000003; ok=True
for k in range(len(fac)):
    Pk=sp.Integer(1)
    for j,f in enumerate(fac):
        if j!=k: Pk*=f
    ck=[int(a)%pr for a in sp.Poly(sp.expand(Pk),x).all_coeffs()]
    R=np.zeros((n,n),dtype=np.int64)
    for a in ck:
        R=(R@M)%pr; R[np.diag_indices(n)]=(R[np.diag_indices(n)]+a)%pr
    ok&=bool(R.any())
print('every factor needed (mod',pr,'):',ok)
