# Independent check of the package TqFermatQuotient: delta_q, G_q(m), comparison with exact L_q(m) recomputed by tq_blocklen_check.py, statistics up to 3000.
from math import isqrt
from statistics import median, mean
def isprime(n): return n>1 and all(n%d for d in range(2,isqrt(n)+1))
def factors(n):
    f=set(); d=2
    while d*d<=n:
        while n%d==0: f.add(d); n//=d
        d+=1
    if n>1: f.add(n)
    return f
def admissible(q):
    o=q*(q-1); M=q*q
    return all(pow(2,o//p,M)!=1 for p in factors(o))
def delta(q):
    N=q-1; a=((pow(2,N,q*q)-1)//q)%q
    # discrete log of a to base 2 mod q by brute force
    x=1; l=0
    while x!=a: x=x*2%q; l+=1
    d=(-l)%N
    return N,a,l,(d if d else N)
adm=[q for q in range(3,3001) if isprime(q) and admissible(q)]
print('admissible primes <=3000:',len(adm))
Lex={ # values recomputed by my own program (tq_blocklen_check.py) in this session
 3:(4,7,10,12),5:(8,13,18,23),11:(20,35,43,56),13:(24,43,52,69),19:(36,58,76),29:(56,111,140),37:(72,143,180),53:(104,171,213),59:(116,228,282),61:(120,225,276),
 67:(132,247),83:(164,251),101:(200,311),107:(212,409)}
bad=0;n=0
for q,t in Lex.items():
    N,a,l,d=delta(q)
    for m,L in enumerate(t,1):
        G=2*N+(m-1)*(N+d); n+=1
        if L>G: bad+=1; print('VIOLATION',q,m,L,G)
    if len(t)>=2:
        G2=3*N+d; print(q,'a=%d log=%d delta=%d'%(a,l,d),'G2=%d L2=%d'%(G2,t[1]),'q/(q-1+delta)=%.4f'%(q/(N+d)))
print('compared',n,'values, violations',bad)
r=[(q/(delta(q)[0]+delta(q)[3]),q) for q in adm]
vals=[x for x,_ in r]
print('min %.4f (q=%d) median %.4f mean %.4f max %.4f (q=%d)'%(min(vals),min(r)[1],median(vals),mean(vals),max(vals),max(r)[1]))
print('a=1:',[q for q in adm if delta(q)[1]==1]); print('delta=1:',[q for q in adm if delta(q)[3]==1])
print('2^q = q+2 mod q^2:',[q for q in adm if pow(2,q,q*q)==q+2])
print('q=139:',delta(139))
print('G29(4)=',2*28+3*(28+28),'G37(4)=',2*36+3*(36+36))
