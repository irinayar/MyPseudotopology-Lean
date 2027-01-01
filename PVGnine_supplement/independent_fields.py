"""Boundary laws on n=q+1 sites with n(n-1)/2 patterns and linearly independent vectors phi(x); q is an odd prime power.
usage: python independent_fields.py bound [direct]     (all odd prime powers 7 <= q < bound)

Let h=(q-1)/2, let R be the set of the nonzero squares of the field with q elements, and D_v = (R without 1) together with v,
where v=0 or v is not a square. For r=1,...,h-1 let P_r(v) be the sum of (x-y)^(2r) over all x,y in D_v; this is an element of
the field. The program looks for the first v such that no P_r(v) is 0. If q = 1 mod 4 it also needs |g|>=2, and, if 8 divides
q-1, that 3|g|-1 is not divisible by p; here g is half the sum of the quadratic characters of x-y over all x,y in D_v.
For v=0 it also compares the values P_r(0) with the formula of the article. All numbers are integers.
A field element is a number 0,...,q-1; its digits to the base p are the coefficients of a polynomial.
With the word direct the program also writes down, for q < 50, all n(n-1)/2 patterns of the theorem with their probabilities,
checks the law pair by pair with fractions, and computes the rank of the vectors phi(x) modulo the prime 1000003."""
import sys
import numpy as np
from math import gcd
from fractions import Fraction
def factor(q):
    p=next(d for d in range(2,q+1) if q%d==0); e=0
    while q%p==0: q//=p; e+=1
    return (p,e) if q==1 and p>2 else None
class Field:
    def __init__(s,p,e):
        s.p,s.e,s.q=p,e,p**e; q=s.q; s.pw=np.array([p**i for i in range(e)],dtype=np.int64)
        s.dig=np.array([[x//p**i%p for i in range(e)] for x in range(q)],dtype=np.int64)
        f=[l for l in range(2,q) if (q-1)%l==0 and all(l%d for d in range(2,int(l**.5)+1))]
        for code in range(q):                       # x^e = m with a polynomial m such that powers of some b give all elements
            m=[code//p**i%p for i in range(e)]
            for b in ([code] if e==1 else [p]):     # e=1: b is a number; e>1: b is the element x
                if b==0: continue
                a=[1]+[0]*(e-1); L=[1]
                for _ in range(q-2):
                    if e==1: a=[a[0]*b%p]
                    else: t=a[-1]; a=[(u+t*w)%p for u,w in zip([0]+a[:-1],m)]
                    c=sum(u*p**i for i,u in enumerate(a))
                    if c==1 or c==0: break
                    L.append(c)
                if len(L)==q-1 and len(set(L))==q-1:
                    s.exp=np.array(L,dtype=np.int64); s.log=np.zeros(q,dtype=np.int64); s.log[s.exp]=np.arange(q-1); return
        raise ValueError
    def sub(s,A,b): return ((s.dig[A]-s.dig[b])%s.p)@s.pw
def differences(F,D):
    D=np.array(D); c=np.zeros(F.q,dtype=np.int64)
    for y in D: np.add.at(c,F.sub(D,y),1)
    return c                                        # c[j] = number of (x,y) in D x D with x-y=j
def power_sums(F,c):
    h=(F.q-1)//2; i=np.arange(F.q-1); w=c[F.exp]; out=np.zeros((h-1,F.e),dtype=np.int64)
    w=w[:h]                                         # exp[i+h] = -exp[i], and c[-j]=c[j]
    for r in range(1,h): out[r-1]=2*(w@F.dig[F.exp[2*r*i[:h]%(F.q-1)]])%F.p
    return out
def formula(F):                                     # the values P_r(0) of the article
    h=(F.q-1)//2; p=F.p; half=(p+1)//2; out=np.zeros((h-1,F.e),dtype=np.int64); b=1; B=[1]
    for s in range(1,h): b=b*(h-s+1)//s; B.append(b%p)
    for r in range(1,h): out[r-1,0]=-1%p if 2*r<h else -half%p if 2*r==h else (B[2*r-h]-1)%p
    return out
def search(F,first=None):
    q,p=F.q,F.p; h=(q-1)//2; R=sorted(int(x) for x in F.exp[::2]); Q=set(R); tried=0
    for v in [0]+[x for x in range(1,q) if x not in Q]:
        tried+=1; D=[x for x in R if x!=1]+[v]; c=differences(F,D); assert c.sum()==h*h and c[0]==h
        P=power_sums(F,c)
        if v==0: assert (P==formula(F)).all()
        if not P.any(1).all(): continue
        g=None
        if q%4==1:
            s=int(c[F.exp[::2]].sum()-c[F.exp[1::2]].sum()); assert s%2==0; g=s//2
            if abs(g)<2 or (q%8==1 and (3*abs(g)-1)%p==0): continue
        return v,tried,g
def direct(F,v,g):
    q=F.q; h=(q-1)//2; n=q+1; dig=F.dig; num=lambda a: int(a@F.pw)
    add=lambda a,b: num((dig[a]+dig[b])%F.p)
    mul=lambda a,b: 0 if a==0 or b==0 else int(F.exp[(F.log[a]+F.log[b])%(q-1)])
    for a in range(q):                                # the distributive law shows that exp and log belong to a field
        for b in range(q):
            assert all(mul(a,add(b,c))==add(mul(a,b),mul(a,c)) for c in range(0,q,max(1,q//7)))
    R=[int(x) for x in F.exp[::2]]; D=[x for x in R if x!=1]+[v]; allF=set(range(q)); pat=[]
    def orbit(E,plus,w):
        for t in range(q):
            T={add(x,t) for x in E}; pat.append((T|{q} if plus else allF-T,w/q))
    if q%4==3:
        for i,u in enumerate(R):
            E=[mul(u,x) for x in D]
            if i<h//2: orbit(E,True,Fraction(1,h))
            elif i<h-1: orbit(E,False,Fraction(1,h))
            else: orbit(E,True,Fraction(1,2*h)); orbit(E,False,Fraction(1,2*h))
    else:
        d=0 if h//2%2 else (1 if g>0 else -1); z=Fraction(2)/(h+2+Fraction(d*h,g)); m=h//2-1
        plus={1:(m+d)//2,-1:(m-d)//2}; orbit(R,True,z)
        for i in range(h):                            # exp[i], i<h, are representatives of the classes {u,-u}
            c=1 if i%2==0 else -1; E=[mul(int(F.exp[i]),x) for x in D]; w=(1-z)/h+c*z/(2*g)
            orbit(E,plus[c]>0,w); plus[c]-=1
    assert len(pat)==n*(n-1)//2 and all(len(T)==n//2 and w>0 for T,w in pat)
    den=1
    for _,w in pat: den=den*w.denominator//gcd(den,w.denominator)
    X=np.array([[int(i in T) for i in range(n)] for T,_ in pat],dtype=np.int64); W=np.array([int(w*den) for _,w in pat],dtype=np.int64)
    G=(X*W[:,None]).T@X; I,J=np.triu_indices(n,1)
    assert (2*np.diag(G)==den).all() and (4*(n-1)*G[I,J]==(n-2)*den).all()
    M=X[:,I]*X[:,J]; L=1000003; r=0
    for c in range(len(M)):
        nz=np.flatnonzero(M[r:,c]); assert len(nz)
        j=r+int(nz[0]); M[[r,j]]=M[[j,r]]; M[r]=M[r]*pow(int(M[r,c]),-1,L)%L; M[r+1:]=(M[r+1:]-M[r+1:,c:c+1]*M[r])%L; r+=1
    return r
if __name__=='__main__':
    B=int(sys.argv[1]); n=first=0; most=0
    for q in range(7,B,2):
        f=factor(q)
        if f is None: continue
        F=Field(*f); a=search(F); n+=1
        if a is None: print(q,'NOTHING FOUND',flush=True); continue
        most=max(most,a[1]); first+=a[0]==0
        print(q,*(['= %d^%d'%f] if f[1]>1 else []),'v =',a[0],'trials',a[1],*(['g =',a[2]] if a[2] is not None else []),
              *(['direct check: rank',direct(F,a[0],a[2])] if len(sys.argv)>2 and q<50 else []),flush=True)
    print(n,'prime powers; v = 0 works for',first,'of them; at most',most,'trials')
