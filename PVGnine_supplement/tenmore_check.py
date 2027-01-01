"""Exact check of the test functions found by tenmore_tests.py.
usage: python tenmore_check.py n blocks.json certificates.json

For every block matrix in blocks.json this program builds the n x n matrices S, C and Q of the article and checks that S has
the right row sums, C 1 = 0 and Q 1 = 0. It puts single sites of one part with equal rows of Q into groups; the other groups
are the blocks. For the certificate (u0,Y,u1,Y1) let U(x) = u0 + s^T Y s and U'(x) = u1 + s^T Y1 s, where s_a is the sum of x
over the group a. The program checks
  (1) U'(x) >= 0 and U(x) + h(x) U'(x) >= 0 for all balanced x in {1,-1}^n, where h(x) = x^T (Q+J)^(-1) x,
  (2) (7-e) u0 + <Y,Q> + (n+10) u1 + <Y1,C> < 0 with e = 4/(n-2); here Q and C are summed over the groups.
Then the block matrix does not belong to a law with n+10 classes. All numbers are integers or fractions. In (1) the program
uses a lower bound of h(x) with the denominator 2^bits; this is enough because U'(x) >= 0."""
import sys,json
from fractions import Fraction as Fr
import numpy as np
def inverse(M):
    m=len(M); A=[[Fr(v) for v in r]+[Fr(int(i==j)) for j in range(m)] for i,r in enumerate(M)]
    for i in range(m):
        assert A[i][i]>0                         # all pivots are positive, so the symmetric matrix M is positive definite
        z=A[i][i]; A[i]=[v/z for v in A[i]]
        for r in range(m):
            if r!=i and A[r][i]!=0: z=A[r][i]; A[r]=[a-z*b for a,b in zip(A[r],A[i])]
    return [r[m:] for r in A]
def vectors(k):
    U=np.zeros((1,0),np.int16); rest=sum(k)
    for a in k:
        rest-=a; v=np.arange(-a,a+1,2,dtype=np.int16); U=np.hstack([np.repeat(U,len(v),0),np.tile(v,len(U))[:,None]]); U=U[abs(U.sum(1))<=rest]
    return U
def quad(u,Y):
    assert sum(abs(v) for r in Y for v in r)*int(abs(u).max())**2<2**62
    return ((u@np.array(Y,dtype=np.int64))*u).sum(1)
def check(n,st,ct):
    e=Fr(4,n-2); d,bl,ad=st; kb=[b[1] for b in bl]; own=[a for a in range(len(kb)) for _ in range(kb[a])]; c=[1 if bl[a][0]==1 else -1 for a in own]
    assert len(own)==n and sum(c)==2*d
    S=[[0 if i==j else 1 if own[i]==own[j] else ad[own[i]][own[j]]*(-1 if c[i]==c[j] else 1) for j in range(n)] for i in range(n)]
    for i in range(n): assert 2*sum(S[i])==(-(5+d) if c[i]==1 else -(5-d)) and all(S[i][j]==S[j][i] for j in range(n))
    C=[[(n+10)*(i==j)-1+c[i]*c[j]+4*S[i][j] for j in range(n)] for i in range(n)]
    Q=[[(6-2*e)*(i==j)+e+c[i]*c[j]+4*S[i][j] for j in range(n)] for i in range(n)]
    assert all(sum(r)==0 for r in C) and all(sum(r)==0 for r in Q)
    gr={}
    for i in range(n): gr.setdefault((c[i],tuple(ad[own[i]])) if kb[own[i]]==1 else own[i],[]).append(i)
    gr=sorted(gr.values(),key=lambda I:own[I[0]]); m=len(gr); k=[len(I) for I in gr]; lam=[]
    for I in gr:                                 # Q is constant between groups, and lam + constant*J inside a group
        o=Q[I[0]][I[1]] if len(I)>1 else Fr(0); l=Q[I[0]][I[0]]-o if len(I)>1 else Fr(1); lam.append(l); assert l>0
        for i in I: assert all(Q[i][j]==(Q[I[0]][j] if j not in I else o+l*(i==j)) for j in range(n)) or len(I)==1
    T=[[sum(Q[i][j]+1 for i in I for j in L) for L in gr] for I in gr]; H=inverse(T); SH=1<<ct['bits']
    HI=[[(v.numerator*SH)//v.denominator for v in [H[a][b]-(Fr(1,k[a])/lam[a] if a==b else 0) for b in range(m)]] for a in range(m)]
    h0=sum(Fr(k[a])/lam[a] for a in range(m)); h0=(h0.numerator*SH)//h0.denominator-n*n
    U=vectors(k); ok=True                        # an entry of HI is too small by less than 1, and |s_a s_b| summed is at most n^2
    for i in range(0,len(U),100000):
        u=U[i:i+100000].astype(np.int64); f=quad(u,ct['Y1'])+ct['u1']; g=quad(u,ct['Y'])+ct['u0']; hl=quad(u,HI)+h0
        ok=ok and bool((f>=0).all()) and bool((f.astype(object)*hl.astype(object)+g.astype(object)*SH>=0).all())
    tot=(7-e)*ct['u0']+(n+10)*ct['u1']+sum(ct['Y'][a][b]*(T[a][b]-k[a]*k[b])+ct['Y1'][a][b]*sum(C[i][j] for i in gr[a] for j in gr[b]) for a in range(m) for b in range(m))
    return ok and tot<0,len(U),tot
if __name__=='__main__':
    n=int(sys.argv[1]); A=json.load(open(sys.argv[2])); X=json.load(open(sys.argv[3])); assert len(A)==len(X); good=0
    for i,(st,ct) in enumerate(zip(A,X)):
        if ct is None: print(i,'no certificate'); continue
        ok,N,tot=check(n,st,ct); good+=ok
        print(i,'parts',n//2+st[0],n//2-st[0],'vectors',N,'sum %.1f'%float(tot),'excluded' if ok else 'NOT EXCLUDED',flush=True)
    print(good,'of',len(A),'block matrices are excluded')
