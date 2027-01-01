"""Theorem 4.18 of PVGnine for primes q = p, with the closed formula of part (3).   usage: python independent_formula.py first bound

For a prime p >= 7, h = (p-1)/2 and t = 0 or t a nonsquare let D_t = (R without 1) together with t, where R is the set of the
nonzero squares modulo p. For even e with 2 <= e <= 2h-2 and e != h part (3) of the theorem gives
    P(D_t) = 1 + C(e,h)(-1)^(e-h) - t^e - C(e,h)(-t)^(e-h) - 2(1-t)^e      (mod p), with C(e,h) = 0 for e < h,
where 0^0 = 1. For e = h (only if p = 1 mod 4) P = -1/2 for t = 0 and P = 5/2 - 2 chi(1-t) otherwise, and
g(D_t) = h/2 for t = 0 and g(D_t) = 1 - h/2 - chi(t-1) otherwise. The program takes the first t (0, then the nonsquares in
increasing order) for which no P is 0 and, if p = 1 mod 4, |g| >= 2 and (if p = 1 mod 8) 3|g|-1 is not divisible by p.
It does not compute any sum over pairs; so it is a check of the other two programs that is independent of their method."""
import sys
import numpy as np
def primes(a,b):
    s=np.ones(b,bool); s[:2]=False
    for i in range(2,int(b**.5)+1):
        if s[i]: s[i*i::i]=False
    return [int(x) for x in np.flatnonzero(s) if x>=a]
def powers(x,m,p):
    """x^0,...,x^m modulo p, by doubling the list"""
    out=np.ones(1,dtype=np.int64)
    while len(out)<m+1:
        out=np.concatenate([out,out*pow(int(x),len(out),p)%p])
    return out[:m+1]
def search(p):
    h=(p-1)//2; chi=lambda a: 0 if a%p==0 else (1 if pow(a,h,p)==1 else -1)
    e=np.arange(2,2*h-1,2,dtype=np.int64); e=e[e!=h]
    fact=np.ones(2*h,dtype=np.int64)
    for i in range(1,2*h): fact[i]=fact[i-1]*i%p
    inv=lambda a: pow(int(a),p-2,p)
    C=np.zeros(len(e),dtype=np.int64); big=e>h
    C[big]=fact[e[big]]*inv(fact[h])%p*np.array([inv(fact[x]) for x in e[big]-h],dtype=np.int64)%p
    sgn=np.where((e-h)%2==0,1,p-1)
    tried=0
    for t in [0]+[x for x in range(2,p) if chi(x)==-1]:
        tried+=1
        T=powers(t,2*h,p); M=powers(p-t,h,p); O=powers(1-t,2*h,p)
        te=T[e] if t else np.zeros(len(e),dtype=np.int64)
        mt=np.zeros(len(e),dtype=np.int64)
        if t: mt[big]=M[e[big]-h]
        val=(1+C*sgn-te-C*mt-2*O[e])%p
        if not val.all(): continue
        g=None
        if p%4==1:
            half=(p+1)//2
            Ph=(p-half)%p if t==0 else (5*half-2*chi(1-t))%p
            if Ph==0: continue
            g=h//2 if t==0 else 1-h//2-chi(t-1)
            assert (2*g-Ph)%p==0                  # P_{h/2} = 2g, as in the proof of part (1)
            if abs(g)<2 or (p%8==1 and (3*abs(g)-1)%p==0): continue
        return t,tried,g
if __name__=='__main__':
    a,b=int(sys.argv[1]),int(sys.argv[2]); n=0; most=0; zero=0
    for p in primes(max(a,7),b):
        r=search(p); n+=1
        if r is None: print(p,'NOTHING FOUND',flush=True); continue
        most=max(most,r[1]); zero+=r[0]==0
        print(p,'v =',r[0],'trials',r[1],*(['g =',r[2]] if r[2] is not None else []),flush=True)
    print(n,'primes; v = 0 works for',zero,'of them; at most',most,'trials')
