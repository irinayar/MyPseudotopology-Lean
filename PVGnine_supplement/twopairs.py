# Checks for the case of two exchanged pairs in the proposition on symmetries of laws with 30 classes. Integers and fractions only.
# python twopairs.py
import random
from fractions import Fraction as Q
from math import ceil
W=lambda t:Q(t*t-4,32)
random.seed(18)
# sites 0,1 | 2,3 are the exchanged pairs, 4..17 are fixed
S=[1,0,3,2]+list(range(4,18)); dot=lambda x,y:sum(a*b for a,b in zip(x,y)); act=lambda x:[x[S[i]] for i in range(18)]
def pattern(kind):
    e=random.choice((1,-1)); g=random.choice((1,-1)); b=random.choice((1,-1))
    h={'A':[e,-e,b,b],'B':[b,b,e,-e],'same':[e,-e,e,-e],'opp':[e,-e,-e,e],'fix':[e,e,b,b]}[kind]
    n=7-sum(h)//2; o=[1]*n+[-1]*(14-n); random.shuffle(o); return h+o
# 1. smallest values of W(x,y)+W(x,sy) for different orbits, and the value W(x,sx)
K=['A','B','same','opp']; low={}; own={}
def sumW(x,y): return W(dot(x,y))+W(dot(x,act(y)))
for a in K:
    own[a]={W(dot(x,act(x))) for x in (pattern(a) for _ in range(200))}
    for b in K:
        low[a,b]=min(sumW(pattern(a),pattern(b)) for _ in range(4000))
print('W(x,sx):',{a:[str(v) for v in own[a]] for a in K})
print('least W(x,y)+W(x,sy):',{a+'-'+b:str(low[a,b]) for a in K for b in K})
assert own=={'A':{6},'B':{6},'same':{3},'opp':{3}}
assert all(low[a,b]==(1 if a==b and a in('same','opp') else 0) for a in K for b in K)
# the same from the formula (p^2+q^2-4)/16: p = product of the symmetric parts, q = product of the others
for _ in range(20000):
    a,b=random.choice(K),random.choice(K); x,y=pattern(a),pattern(b); sx=[u+v for u,v in zip(x,act(x))]; p=Q(dot(sx,y),2); q=dot(x,y)-p
    assert sumW(x,y)==Q(p*p+q*q-4,16)
# 2. all numbers of orbits (a,b,c,e): the possible interval for d
left=[]
for k in range(1,16):
    f=30-2*k
    for a in range(k+1):
        for b in range(k+1-a):
            for c in range(k+1-a-b):
                e=k-a-b-c; lo=max(Q(10),Q(90-10*min(a,b))); g=min(c,e)
                hi=min(Q(90),Q(320*g,12+g),Q(10+8*f))
                if lo<=hi: left.append(((a,b,c,e),f,str(lo),str(hi)))
print('possible numbers of orbits, fixed classes, interval for d:',left)
assert left==[((0,0,5,5),10,'90','90'),((1,1,4,4),10,'80','80')]
# 3. the rows of the table in the article: least k from below and largest k from above, on a fine grid of d and at the ends
def least(d): return 2*ceil((90-d)/10)+2*ceil(12*d/(320-d))
def most(d): return 15-ceil((d-10)/16)
ok=[d for d in (Q(j,1000) for j in range(10000,90001)) if least(d)<=most(d)]
print('values of d on the grid with least k <= largest k:',[str(d) for d in ok]); assert ok==[80,90]
# 4. an 8x8 matrix with 0 on the diagonal and +-1 elsewhere has an odd determinant
def det(M):
    M=[[Q(v) for v in r] for r in M]; n=len(M); D=Q(1)
    for i in range(n):
        p=next((r for r in range(i,n) if M[r][i]),None)
        if p is None: return Q(0)
        if p!=i: M[i],M[p]=M[p],M[i]; D=-D
        D*=M[i][i]
        for r in range(i+1,n):
            z=M[r][i]/M[i][i]; M[r]=[u-z*v for u,v in zip(M[r],M[i])]
    return D
for _ in range(2000):
    M=[[0]*8 for _ in range(8)]
    for i in range(8):
        for j in range(i): M[i][j]=M[j][i]=random.choice((1,-1))
    assert det(M)%2==1
    assert det([[M[i][j]-2*(i==j) for j in range(8)] for i in range(8)])!=0
print('all checks passed')
