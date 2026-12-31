"""Laws with exactly 30 classes on 18 sites and a permutation of order p of the sites, p=7 (two cycles) or p=5 (three cycles).
Integers and fractions. Weights are in the unit 1/170. The reductions are in the proof of the proposition on symmetries of laws with 30 classes. Usage: symmetry30.py 7 or symmetry30.py 5."""
import sys,time
from fractions import Fraction as F
from itertools import product,combinations,combinations_with_replacement
p=int(sys.argv[1]); c={7:2,5:3}[p]; phi=18-p*c; N=6; t0=time.time()
# signed types: sums a_1..a_c on the cycles, signs on the fixed sites, total 0
T=[a+z for a in product(range(-p,p+1,2),repeat=c) for z in product((1,-1),repeat=phi) if sum(a)+sum(z)==0]
const=[all(abs(v)==p for v in t[:c]) for t in T]
D=lambda s,t:sum(s[i]*t[i] for i in range(c))+p*sum(s[i]*t[i] for i in range(c,c+phi))
n=len(T); G=[[D(s,t) for t in T] for s in T]
neg=[sum(1<<j for j in range(n) if G[i][j]<=0) for i in range(n)]
cap=[8 if const[i] else 8*p for i in range(n)]; ncon=2 if p==7 else 0
print('signed types',n,'constant on the cycles',sum(const))
# target: sum M_o t_o t_o^T on sums: cycles a,b: -10p^2 (a!=b), 180p-10p^2 (a=b); cycle-site -10p; site-site -10, diagonal 170
m=c+phi
I=[(i,j) for i in range(m) for j in range(i,m)]
def tgt(i,j):
    r=-10*(p if i<c else 1)*(p if j<c else 1)
    return r+(180*(p if i<c else 1) if i==j else 0)
B=[tgt(i,j) for i,j in I]
def solve(S):
    A=[[F(T[s][i]*T[s][j]) for s in S]+[F(b)] for (i,j),b in zip(I,B)]
    r=0
    for k in range(len(S)):
        q=next((x for x in range(r,len(A)) if A[x][k]!=0),None)
        if q is None: return 'free'
        A[r],A[q]=A[q],A[r]; v=A[r][k]; A[r]=[a/v for a in A[r]]
        for x in range(len(A)):
            if x!=r and A[x][k]!=0:
                f=A[x][k]; A[x]=[a-f*b for a,b in zip(A[x],A[r])]
        r+=1
    if any(row[-1]!=0 for row in A[r:]): return None
    return [A[k][-1] for k in range(len(S))]
cnt=0; sols={}; free=0
# all signs can be chosen such that the products of different vectors are <=0; the vectors may be listed in the order of their index
def rec(S,al,cc):
    global cnt,free
    if len(S)==N:
        if cc!=ncon: return
        cnt+=1
        # a simplex: numbers n_o>0 or 0 with M_o G_oo=180p(1-n_o^2); necessary linear test first
        w=solve(S)
        if w=='free': free+=1; print('free',[T[s] for s in S]); return
        if w and all(0<x<=cap[s] for x,s in zip(w,S)):
            key=canon(S,w); sols[key]=sols.get(key,0)+1
        return
    while al:
        i=(al&-al).bit_length()-1; al&=al-1
        q=cc+const[i]
        if q>ncon or (len(S)+1-q>N-ncon): continue
        rec(S+[i],al&neg[i],q)
def canon(S,w):
    best=None
    from itertools import permutations
    for a in permutations(range(c)):
        for b in permutations(range(c,m)):
            r=[]
            for s,x in zip(S,w):
                t=tuple(T[s][i] for i in a+b); r.append((max(t,tuple(-v for v in t)),x))
            r=tuple(sorted(r))
            if best is None or r<best: best=r
    return best
if len(sys.argv)>2 and sys.argv[2]=='count':
    from collections import Counter
    print(Counter(bin(x).count('1') for x in neg)); sys.exit()
rec([],(1<<n)-1,0)
print('sets of six vectors with products <=0',cnt,'with free weights',free,'solutions up to names',len(sols),'%.0f s'%(time.time()-t0))
for k in sols: print(sols[k],[(t,str(x)) for t,x in k])
