# Exact checks of the numerical claims in ChatGPT Hourly011855 R02-R20 and Hourly011954 R17, R18 (Fractions / enumeration).
from fractions import Fraction as F
from itertools import combinations,product
import math
ok=lambda c,m: print(('OK  ' if c else 'FAIL'),m)
# R03 chain of three sites, weights (4,4,1,1): faces = adjacent threshold pairs
ok(all(8>5*R for R in [F(1),F(3,2),F(159,100)]) and 8<=5*F(8,5) and 4-F(4)==0 and 8-2*4==0,'R03 source range R<8/5, exact range R<4, tie at R=4')
# R05 four paths, r=1/2
r=F(1,2); ok(6*r**4==F(96,256) and 6*r**4+r**8==F(97,256),'R05 chi^2 96/256 pairs, 97/256 exact')
# R06 three readers
m=min(1+F(x*y,2)+F(x*z,2)+F(y*z,10) for x,y,z in product([1,-1],repeat=3))/8
ok(m==F(1,80) and F(1,4)/F(1,10)==F(5,2),'R06 smallest atom 1/80, required a^2=5/2')
# R07 common reveal rate
def rate(r,s): return 4*min(1+r,1+s)/8+4*min(1-r,1-s)/8
ok(rate(0,F(1,2))==F(3,4) and rate(0,1)==F(1,2),'R07 rates 3/4 and 1/2')
# R08 parity coarsening
ok(all((1+r)/2*F(1,2*(1+r))==F(1,4) for r in [F(0),F(1,3),F(1)]),'R08 displayed frequency 1/4 for every r')
# R09 path with three vertices
def gain(p,q):
    t=F(0)
    for e in product([0,1],repeat=2):
        w=F(1,4); comp={0:0,1:0 if e[0] else 1}; comp[2]=comp[1] if e[1] else 2
        t+=w*len({comp[p],comp[q]})
    return t
ok(gain(1,0)==F(3,2) and gain(0,2)==F(7,4) and max(gain(a,b) for a,b in combinations(range(3),2))==F(7,4),'R09 gains 3/2 and 7/4')
# R12 m=6: six distinct nonzero functionals on F_2^3 -> uniform on 8 outputs, pairwise independent
fs=[v for v in product([0,1],repeat=3) if any(v)][:6]
outs={}
for x in product([0,1],repeat=3):
    o=tuple(sum(a*b for a,b in zip(f,x))%2 for f in fs); outs[o]=outs.get(o,0)+1
ok(len(outs)==8 and F(1,6+2)==F(1,8),'R12 m=6: 8 equally likely outputs, cap 1/8')
# R13 parity of K for balanced laws; m=4 interval collapses
ok(all(F(4,7)-(1-F(2,4))*e==F(4,7)-2*e/4 for e in [F(0),F(1,10)]),'R13 m=4: both bounds 4/7 - eta/2')
# R14
ok((1+F(400,9801))/18==F(10201,176418),'R14 collision floor 10201/176418')
# R15 six-cycle on 4-subsets of 8 sites
S=[frozenset(c) for c in combinations(range(8),4)]
sig=lambda s: frozenset(((x+1)%6 if x<6 else x) for x in s)
seen=set(); sizes={}
for s in S:
    if s in seen: continue
    o=[s]; t=sig(s)
    while t!=s: o.append(t); t=sig(t)
    seen|=set(o); sizes[len(o)]=sizes.get(len(o),0)+1
ok(sizes=={2:2,3:2,6:10} and F(math.comb(6,2),math.comb(8,4))==F(3,14),'R15 orbits %s, pair probability 3/14'%sizes)
# R16 eight sites, v=(+4,-4)
B=[tuple(1 if i in c else -1 for i in range(8)) for c in combinations(range(8),4)]
v=B[0]; d=[sum(a*b for a,b in zip(v,y)) for y in B]
ok(sum(x in (8,-8) for x in d)==2 and d.count(0)==36 and sum(x in (4,-4) for x in d)==32 and F(sum(x*x for x in d),70)==F(64,7),'R16 masses 2/70, 36/70, 32/70; E(X.v)^2=64/7')
# R17 pair-by-triple incidence on six sites
import numpy as np
P=list(combinations(range(6),2)); T=list(combinations(range(6),3))
M=np.array([[int(set(p)<=set(t)) for t in T] for p in P]); ev=np.round(np.linalg.eigvalsh(M@M.T),9)
ok(sorted(set(ev))==[2,6,12] and list(ev).count(6)==5 and list(ev).count(2)==9,'R17 Gram eigenvalues 12 (1), 6 (5), 2 (9)')
# R19 six sites
B6=[tuple(1 if i in c else -1 for i in range(6)) for c in combinations(range(6),3)]
v=B6[0]; ok(sorted(set(abs(sum(a*b for a,b in zip(v,y))) for y in B6 if y!=v and y!=tuple(-x for x in v)))==[2] and (F(36,5)-4)/32==F(1,10),'R19 class mass 1/10')
# R17 (011954) plane test
x,y,z=1,9,4; ok(x*y-z*z==-7 and x*(x*y-z*z)==-7 and (x+y+2*z)>=0 and (x+y-2*z)>=0,'011954 R17 determinant -7, witness value -7, sign tests pass')
# R18 (011954) four patterns on 18 sites
pos=['012345678','012349ABC','01234DEFG','012569ADE']
vec=[tuple(1 if '0123456789ABCDEFGH'[i] in p else -1 for i in range(18)) for p in pos]
dots=[sum(a*b for a,b in zip(u,w)) for u,w in combinations(vec,2)]
s=[sum(c) for c in zip(*vec)]; ns=sum(c*c for c in s); W=[sum(a*b for a,b in zip(s,u)) for u in vec]
ok(dots==[2]*6 and ns==96 and W==[24]*4 and F(18*96,17*24*28)==F(18,119) and 2*F(18*40,17*20*24)==F(3,17),'011954 R18 caps 18/119 (four) and 3/17 (pairs)')
