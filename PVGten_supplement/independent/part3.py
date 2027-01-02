# Labelled components of the exchange graph on the two laws outside the family of PVGten Theorem 1.1.
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import json
from fractions import Fraction
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'xch.py'),encoding='utf-8').read().split("reps0=json.load")[0]
exec(src)
A=[frozenset(B) for B in json.load(open('all21.json'))]
R=[A[0],A[1]]                      # the two laws found outside the family (classes 20 and 21)
H=[auts(B) for B in R]; h=[len(x) for x in H]
NB=[]
for i in range(2):
    L=[]
    for Q,Rn in exchanges(R[i]):
        N=(R[i]-frozenset(Q))|frozenset(Rn)
        js=[(j,findp(N,R[j])) for j in range(2)]; js=[(j,p) for j,p in js if p is not None]
        assert len(js)==1; j,p=js[0]; assert act(p,N)==R[j]; L.append((N,j,p))
    NB.append(L)
d=[len(x) for x in NB]; print('h =',h,' d =',d)
from sympy.combinatorics import Permutation, PermutationGroup
f={0:list(range(10))}; q=[0]
while q:
    i=q.pop(0)
    for N,j,p in NB[i]:
        if j not in f: f[j]=comp(f[i],inv(p)); q.append(j)
gens=[comp(comp(f[i],inv(p)),inv(f[j])) for i in range(2) for N,j,p in NB[i]]+[comp(comp(f[i],a),inv(f[i])) for i in range(2) for a in H[i]]
G=PermutationGroup([Permutation(g) for g in gens]); K=G.order(); F=3628800
print('|K| =',K,' components',F//K,' size',sum(K//x for x in h),' edges',sum(d[i]*K//h[i] for i in range(2))//2)
print('orbit lengths of K on the sites:',sorted(len(o) for o in G.orbits()), ' transitive:',G.is_transitive())
# direct BFS
start=R[0]; seen={start}; st=[start]; ec=0
while st:
    B=st.pop()
    for Q,Rn in exchanges(B):
        N=(B-frozenset(Q))|frozenset(Rn); ec+=1
        if N not in seen: seen.add(N); st.append(N)
        if len(seen)>200000: break
print('direct BFS: vertices',len(seen),' edges',ec//2)
# all 21 laws: labelled count
allh=[len(auts(B)) for B in A]
print('labelled laws with 18 patterns:',sum(F//x for x in allh),' check from the class sets:',F*(Fraction(60,64)+Fraction(20,9)+Fraction(20,6)+Fraction(20,16)+Fraction(20,144)))
