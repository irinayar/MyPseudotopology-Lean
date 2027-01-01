"""Patterns with linearly independent vectors phi(x) on n=p+1 sites, p prime.
usage: python independent_primes.py bound      (all primes 7 <= p < bound)

Let h=(p-1)/2, let R be the set of the nonzero squares modulo p, and D_v = (R without 1) together with v, where v=0 or v is not a
square. For r=1,...,h-1 let P_r(v) be the sum of (x-y)^(2r) over all x,y in D_v, modulo p. The program looks for the first v
such that all P_r(v) are not 0 modulo p. If p = 1 mod 4 it also needs |g|>=2 and 3|g| != 1 mod p, where g is half the sum of
the quadratic characters of x-y over all x,y in D_v. All numbers are integers."""
import sys
import numpy as np
def prime(n): return n>2 and all(n%d for d in range(2,int(n**.5)+1))
def generator(p):
    m=p-1; f=[q for q in range(2,m+1) if m%q==0 and all(q%d for d in range(2,int(q**.5)+1))]
    return next(g for g in range(2,p) if all(pow(g,m//q,p)!=1 for q in f))
def differences(D,p):
    """number of (x,y) in D x D with x-y=j, for j=0,...,p-1"""
    z=np.zeros(p,dtype=np.int64); z[D]=1; c=np.zeros(p,dtype=np.int64)
    for x in D: c+=np.roll(z[::-1],x+1)           # entry j is z[x-j]
    return c
def power_sums(c,p,g):
    """P_r for r=1,...,h-1; j runs over the squares of the powers of the generator g"""
    h=(p-1)//2; e=np.array([pow(g,i,p) for i in range(h)],dtype=np.int64); w=c[e]%p; sq=e*e%p
    t=np.ones(h,dtype=np.int64); out=np.zeros(h-1,dtype=np.int64)
    for r in range(1,h): t=t*sq%p; out[r-1]=2*int((t*w%p).sum())%p
    return out
def search(p):
    h=(p-1)//2; g=generator(p); R=sorted({x*x%p for x in range(1,p)}); Q=set(R); tried=0
    for v in [0]+[x for x in range(1,p) if x not in Q]:
        tried+=1; D=[x for x in R if x!=1]+[v]; c=differences(D,p); assert c.sum()==h*h and c[0]==h
        if not power_sums(c,p,g).all(): continue
        G=None
        if p%4==1:
            s=sum(int(c[j])*(1 if j in Q else -1) for j in range(1,p)); assert s%2==0; G=s//2
            if abs(G)<2 or (3*abs(G)-1)%p==0: continue
        return v,tried,G
if __name__=='__main__':
    B=int(sys.argv[1]); n=0; most=0
    for p in range(7,B):
        if not prime(p): continue
        a=search(p); n+=1
        if a is None: print(p,'NOTHING FOUND',flush=True); continue
        most=max(most,a[1]); print(p,'v =',a[0],'number of trials',a[1],*(['g =',a[2]] if a[2] is not None else []),flush=True)
    print(n,'primes, at most',most,'trials')
