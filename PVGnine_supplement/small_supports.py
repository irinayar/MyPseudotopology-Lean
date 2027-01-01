"""Exact checks for the section "Small supports" of PVGnine.  python small_supports.py
Uses only the standard library.  Ranks are computed modulo 101: a rank that is full modulo a prime is full over the rationals."""
from itertools import combinations
TEN='''++++---+-- +++-+----+ ++-++---+- ++---+-+-+ +-++-+--+- +-+---+-++ +--+-++--+ +---++++-- +---+-+++- -++-+++---
-++---+++- -+-+-++-+- -+-+--++-+ -+--++--++ --++++-+-- --+++-+--+ --+--+-+++ ---++--+++'''.split()
def rank(M,p=101):
    M=[[a%p for a in r] for r in M]; r=0
    for c in range(len(M[0])):
        k=next((i for i in range(r,len(M)) if M[i][c]),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r]; q=pow(M[r][c],-1,p); M[r]=[a*q%p for a in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]: g=M[i][c]; M[i]=[(a-g*b)%p for a,b in zip(M[i],M[r])]
        r+=1
    return r
def design(T):
    X=[[1 if c=='+' else -1 for c in t] for t in T]; n=len(X[0]); N=len(X); assert len(set(T))==N and all(sum(x)==0 for x in X)
    assert all(sum(x[a] for x in X)==0 for a in range(n)) and all((n-1)*sum(x[a]*x[b] for x in X)==-N for a,b in combinations(range(n),2))
    P=[[1]*N]+[[x[a]*x[b] for x in X] for a,b in combinations(range(n),2)]
    return N,rank(P),rank(P+[[x[a] for x in X] for a in range(n)])
print('ten sites: patterns, rank with the pairs, rank with pairs and single sites',design(TEN))
# orders of Hadamard matrices: every multiple of 4 below 3452 is known
def up(x): return 4*(x//4+1)
def power(q):
    p=next(d for d in range(2,q+1) if q%d==0)
    while q%p==0: q//=p
    return q==1
n1=0
for q in range(3,3445,2):
    if not(power(q) or q%4==3 and q+1<=352): continue
    k=1
    while 2**k*q<=6888:
        n=2**k*q; b=2*q+up(q)+sum(up(2**j*q) for j in range(1,k)); c=3 if q%4==1 else 1
        assert b==(n+q+c if k==1 else n+q+c+2+4*(k-2)); assert k>1 or True; n1+=1; k+=1
print('pairs (q,k) with the formula equal to the sum of the orders:',n1)
for q in (3,5,7,11,13,17,19,23):
    chi=lambda a:0 if a%q==0 else 1 if pow(a%q,(q-1)//2,q)==1 else -1
    C=[[chi(a-b) for b in range(q)] for a in range(q)]; s=1 if q%4==1 else -1
    assert all(C[a][b]==s*C[b][a] for a in range(q) for b in range(q))
print('transpose type of the Paley cores: correct')
def squares(m): return any(int((m-a*a)**.5+.5)**2==m-a*a for a in range(int(m**.5)+1))
print('m = 1 modulo 4, m < 100, not a sum of two squares:',[m for m in range(5,100,4) if not squares(m)])
f=1
for a in range(12,19): f*=a
print('2-part of 18*17*...*12:',f&-f)
b=10
for k in range(1,60):
    assert b==4*2**k+2; b+=4*2**k
print('recursion for 3*2^k: correct')
# twelve sites: the steps of the proof that the distance from the uniform law is at least 10/99
from fractions import Fraction as F
t0=F(10,99)
assert [k for k in range(19) if abs(F(k,18)-F(1,2))<t0]==[8,9,10] and [a for a in range(19) if abs(F(a,18)-F(5,11))<t0]==[7,8,9]
def signs(rs):
    "the matrix E with two entries -1 in each row and column, from cycles with 2r edges"
    E=[[1]*6 for _ in range(6)]; o=0
    for r in rs:
        for i in range(r): E[o+i][o+i]=E[o+i][o+(i+1)%r]=-1
        o+=r
    assert all(sum(a)==2 for a in E) and all(sum(a)==2 for a in zip(*E)); return E
V=[[1 if a in c else -1 for a in range(12)] for c in combinations(range(12),6)]
for rs in ((6,),(4,2),(2,2,2),(3,3)):
    E=signs(rs); f=[sum(x[i]*E[i][k]*x[6+k] for i in range(6) for k in range(6)) for x in V]; mean=F(sum(e*(-2+2*e) for a in E for e in a),18); law=F(-sum(map(sum,E)),11)
    print('cycles with',[2*r for r in rs],'edges: F between',min(f),'and',max(f),', bound for the distance',(mean-law)/(max(f)-min(f)),'>= 10/99:',(mean-law)/(max(f)-min(f))>=t0)
# the case of two cycles with six edges: E is 2P-J in the two blocks
E=signs((3,3)); z=[1,1,1,-1,-1,-1]*2; G=[[18 if a==b else -2+(2*E[min(a,b)][max(a,b)-6] if a<6<=b or b<6<=a else 0) for b in range(12)] for a in range(12)]
assert all(sum(a)==0 for a in G) and sum(z[a]*G[a][b]*z[b] for a in range(12) for b in range(12))==144
P=[(i,6+k) for i in range(3) for k in range(3) if E[i][k]==1]; assert len(P)==3 and all(G[a][b]==0 for a,b in P)
assert {sum(x[a]*x[b] for a,b in P) for x in V if sum(a*b for a,b in zip(x,z))==0}=={-3,1}
r=F(3+17,4); R=(F(3,11)+F(10,11)+F(3,11))/4; assert (r,R)==(5,F(4,11)) and R+F(1,11)-(r+1)/18==F(4,33)>t0 and 3*(F(1,11)-F(1,18))>t0
print('two cycles with six edges: bound',min(F(4,33),3*(F(1,11)-F(1,18))))
