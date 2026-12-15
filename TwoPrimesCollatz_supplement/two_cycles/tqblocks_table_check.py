# Checks of the table of the package Claude-20261214-130300-TqBlocks: admissible primes, Fermat quotients, bound L<=2m(q-1), strictness, last column, ratio claims.
from math import isqrt
def isprime(n): return n>1 and all(n%d for d in range(2,isqrt(n)+1))
def primroot2sq(q):
    M=q*q; o=q*(q-1); r=True
    ps=[p for p in range(2,o+1) if o%p==0 and isprime(p)]
    return all(pow(2,o//p,M)!=1 for p in ps)
adm=[q for q in range(3,108) if isprime(q) and primroot2sq(q)]
print('admissible primes <=107:',adm,len(adm))
L={3:(4,7,10,12),5:(8,13,18,23),11:(20,35,43,56),13:(24,43,52,69),19:(36,58,76,95),29:(56,111,140,175),37:(72,143,180,210),
   53:(104,171,213,None),59:(116,228,282,None),61:(120,225,276,None),67:(132,247,301,None),83:(164,251,None,None),101:(200,311,None,None),107:(212,409,None,None)}
assert set(L)==set(adm)
a1=[]
for q,t in L.items():
    a=((2**(q-1)-1)//q)%q
    if a==1: a1.append(q)
    for m,v in enumerate(t,1):
        if v is None: continue
        assert v<=2*m*(q-1),(q,m)
    assert t[1]<4*(q-1),q
    best=max((q*m/v for m,v in enumerate(t,1) if v is not None))
    print(q,'a=',a,'L2/(q-1)=%.3f'%(t[1]/(q-1)),'best q*lambda >= %.4f'%best, 'cut-down %.3f'%(int(best*1000)/1000))
print('primes with Fermat quotient 1:',a1)
print('max L4/(4(q-1)) for q<=37:',max(t[3]/(4*(q-1)) for q,t in L.items() if t[3]))
# L_q(2)=4(q-1)-1 cases
print([q for q,t in L.items() if t[1]==4*(q-1)-1])
