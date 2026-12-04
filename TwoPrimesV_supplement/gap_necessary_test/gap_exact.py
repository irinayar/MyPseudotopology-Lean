# Independent integer-only check at e^Y equal to a positive base power; g=0.
from itertools import combinations
LIMIT=1<<24

def powers(b):
    a=[1]
    while a[-1]*b<=LIMIT:a.append(a[-1]*b)
    return a
for p,q in [(2,3),(3,5),(2,7),(5,7)]:
    pp,qq=powers(p),powers(q)
    G=(p-1)*(q-1); B=2*G
    levels=[]
    for T in sorted(set(pp+qq)):
        P=max(v for v in pp if v<=T); Q=max(v for v in qq if v<=T)
        if P>1 and Q>1:levels.append((T,P,Q,pow(Q,-1,P)))
    ns=[n for n in range(-B,B+1) if n]
    hits=late=checks=0
    for (T,P,Q,u),(V,R,S,v) in combinations(levels,2):
        lift=R//P; factor=lift*(S//Q)
        assert (u*lift-factor*v)%R==0
        for n in ns:
            for m in ns:
                z=(n*u*lift-m*v)%R
                if 2*z>R:z-=R
                K=n*factor-m
                assert (z*S-K)%R==0
                checks+=1
                if K and abs(z)*T*T<=B*R:
                    hits+=1
                    if T>=4096:late+=1
    print(p,q,len(levels),checks,hits,late,sep='\t')
