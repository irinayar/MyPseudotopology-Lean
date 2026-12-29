"""Exact rational matrices for the family n_j=4N_j, N_0=1, N_{j+1}=N_j(4N_j+1)^2, and for n=36 with c=1,1,1,9^8.
Orthogonal vectors e_j of norm n+4c_i in Q^n + F, group means moved to the basis of F by reflections (Witt), x_j = part in Q^n."""
from fractions import Fraction as F
from math import isqrt
import sys
def two(a):
    for x in range(isqrt(a)+1):
        y=isqrt(a-x*x)
        if x*x+y*y==a: return x,y
def four(a):
    for x in range(isqrt(a),-1,-1):
        for y in range(isqrt(a-x*x),-1,-1):
            t=two(a-x*x-y*y) if a-x*x-y*y>=0 else None
            if t: return (x,y)+t
def block(a,cnt):   # cnt mutually orthogonal integer vectors of norm a in Z^cnt
    r=isqrt(a)
    if r*r==a: return [[r*(i==j) for j in range(cnt)] for i in range(cnt)]
    t=two(a)
    if t and cnt%2==0: B=[[t[0],t[1]],[-t[1],t[0]]]
    else:
        p,q,r,s=four(a); assert cnt%4==0; B=[[p,q,r,s],[-q,p,-s,r],[-r,s,p,-q],[-s,-r,q,p]]
    b=len(B); return [[B[i%b][j%b] if i//b==j//b else 0 for j in range(cnt)] for i in range(cnt)]
dot=lambda a,b:sum(x*y for x,y in zip(a,b) if x and y)
def build(N,cs):  # cs: dict c->multiplicity
    n=4*N; k=sum(cs.values()); s=sum(t*(N//c+1) for c,t in cs.items()); D=n+k; assert s+1==D and all(N%c==0 for c in cs) and sum(F(t,c) for c,t in cs.items())==4-F(1,N)
    E=[[F(isqrt(n))]+[F(0)]*s]; groups=[]; pos=1; tgt=[[F(1)]*n+[F(0)]*k]; assert isqrt(n)**2==n; fp=n
    for c,t in sorted(cs.items()):
        m=N//c+1; B=block(n+4*c,m*t); V=block(4*c,t)
        for g in range(t):
            ids=[]
            for i in range(g*m,(g+1)*m): ids.append(len(E)); E.append([F(0)]*pos+[F(x) for x in B[i]]+[F(0)]*(D-pos-m*t))
            groups.append((c,ids)); tgt.append([F(0)]*fp+[F(x) for x in V[g]]+[F(0)]*(D-fp-t))
        pos+=m*t; fp+=t
    src=[E[0]]+[[sum(E[i][q] for i in ids)/len(ids) for q in range(D)] for c,ids in groups]
    for i in range(len(src)):   # reflection taking src[i] to tgt[i], fixing the earlier ones
        assert dot(src[i],src[i])==dot(tgt[i],tgt[i]); u=[a-b for a,b in zip(src[i],tgt[i])]; uu=dot(u,u)
        if uu:
            R=lambda x:(lambda h:[a-h*b for a,b in zip(x,u)] if h else x)(2*dot(x,u)/uu); src=[R(x) for x in src]; E=[R(x) for x in E]
        assert src[:i+1]==tgt[:i+1]
    X=[e[:n] for e in E[1:]]; lab=[(c,g) for g,(c,ids) in enumerate(groups) for _ in ids]; lam=F(n,n-1); P=[lam/(n+4*c) for c,g in lab]
    for i in range(s):
        assert sum(X[i])==0
        for j in range(i,s): assert dot(X[i],X[j])==(n if i==j else -4*lab[i][0] if lab[i][1]==lab[j][1] else 0)
    assert sum(P)==1 and all(sum(P[i]*X[i][u] for i in range(s))==0 for u in range(n))
    for u in range(n):
        for w in range(u,n): assert sum(P[i]*X[i][u]*X[i][w] for i in range(s) if X[i][u] and X[i][w])==(1 if u==w else -F(1,n-1))
    print("n",n,"rows",s,"k",k,"c",cs,"exact: Gram matrix, sums, mass, fairness, pair correlations ok; entries +-1:",sum(abs(x)==1 for r in X for x in r),"of",n*s,"max denominator",max(x.denominator for r in X for x in r),flush=True)
build(1,{1:3}); build(9,{1:3,9:8}); build(25,{1:3,5:4,25:4})
N=1; C={1:3}
for j in range(6):
    assert isqrt(N)**2==N and all(N%c==0 for c in C) and sum(F(t,c) for c,t in C.items())==4-F(1,N) and 4*N>=4**(3**j) and N%2; k=sum(C.values()); assert k==8*j+3 and sum(t*(N//c+1) for c,t in C.items())==4*N+k-1
    print("j",j,"k",k,"digits of n",len(str(4*N)),"ok"); d=4*N+1; assert d not in C and d*d not in C; C[d]=4; C[d*d]=4; N*=d*d
