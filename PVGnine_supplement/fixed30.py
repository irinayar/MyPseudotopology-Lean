"""Symmetries of laws with exactly 30 classes on 18 sites: a test of the inequality for the fixed classes. Integers and fractions only.
Part 1: all symmetries of prime order of the 12 sets of classes from laws30.py, their numbers of cycles, and the inequality.
Part 2: the cases of the proof that the inequality excludes."""
import sys,os,io,contextlib
from fractions import Fraction as F
from collections import Counter
sys.path.insert(0,sys.argv[1] if len(sys.argv)>1 else os.path.dirname(os.path.abspath(__file__)))
with contextlib.redirect_stdout(io.StringIO()): import laws30 as L
neg=lambda x:tuple(-a for a in x); can=lambda x:max(x,neg(x))
def bound(r,f,m):
    "32400 r + 324 (m-10r)^2/(f-r) <= m(2560+4m), and 10r <= m; for r<1 there is no condition"
    if r<1: return True
    if f<r or m<10*r: return False
    if f==r: return m==10*r and 32400*r<=m*(2560+4*m)
    return 32400*r+F(324)*(m-10*r)**2/(f-r)<=m*(2560+4*m)
total=Counter(); least={}
for n,(plane,size) in enumerate(sorted(L.O,key=lambda t:t[1])):
    law=[(F(v,3),x) for v,x in L.law(plane,L.G0)]; v={can(x):w for w,x in law}; assert len(v)==30 and sum(v.values())==170
    # sum of x_i x_j over the 30 classes: 2 for the two sites of a pair, -2 for other sites, so symmetries preserve the pairs
    assert all(sum(x[i]*x[j] for x in v)==(2 if j==i+9 else -2) for i in range(18) for j in range(i+1,18))
    # a symmetry is a permutation g of the nine pairs with a choice e of the pairs in which the two sites are exchanged; all choices are tried on the twelve plane classes
    U={can(tuple(-1 if i in l else 1 for i in range(9))) for l in plane}; assert len(U)==12; found=0
    for g in L.aut:
        G={tuple(u[g[i]] for i in range(9)) for u in U}
        for b in range(512):
            e=[1-2*(b>>i&1) for i in range(9)]
            if all(can(tuple(a*q for a,q in zip(u,e))) in U for u in G): assert len(set(e))==1 and L.act(g,plane)==plane; found+=1
    here=Counter(); order=0
    for g in L.aut:
        if L.act(g,plane)!=plane: continue
        for s in (0,1):
            p=[g[i%9]+9*((i//9)^s) for i in range(18)]
            img=lambda x:tuple(x[p[i]] for i in range(18))
            assert {can(img(x)) for x in v}==set(v) and all(v[can(img(x))]==v[x] for x in v); order+=1
            q=list(range(18)); o=0
            while True:
                q=[p[i] for i in q]; o+=1
                if q==list(range(18)): break
            if o not in (2,3): continue
            phi=sum(p[i]==i for i in range(18)); c=(18-phi)//o; here[o,c]+=1
            fx=[x for x in v if can(img(x))==x]; m=sum(v[x] for x in fx); f=len(fx); k=(30-f)//o
            if all(img(x)==x for x in fx): assert bound(phi+c-1-k,f,m),(o,c,f,m)
    assert order==found
    print('set',n+1,'symmetries',order,'of order 2 and 3 by the number of cycles',dict(sorted(here.items()))); total+=here
print('together',dict(sorted(total.items())))
# the pairs (r,f) in the proof; m runs over the fractions with denominator 1000 up to its bound
def feasible(r,f,top): return [F(i,1000) for i in range(int(top*1000)+1) if bound(r,f,F(i,1000))]
for p,c,top in ((7,1,F(25,2)),(7,2,F(25,2)),(5,1,F(20)),(5,2,F(20)),(3,1,F(35)),(3,2,F(35)),(3,3,F(35)),(3,4,F(35)),(3,5,F(35)),(3,6,F(35))):
    phi=18-p*c; out=[]
    for k in range(30//p+1):
        f=30-p*k
        if 170-min(top,8*f)>8*p*k or (p,c)==(7,2) and f>6: continue
        r=phi+c-1-k; q=feasible(r,f,min(top,8*f)); out.append((k,f,r,'possible' if q else 'excluded'))
    print('p',p,'cycles',c,'(k,f,r):',out)
for c in (1,2):
    out=[]
    for k in range(16):
        f=30-2*k; r=17-c-k
        ms=[F(80)] if c==1 else [F(i,100) for i in range(8001)]
        if any(m<=8*f and 170-m<=16*k and bound(r,f,m) for m in ms): out.append((k,f,r))
    print('p 2 cycles',c,'possible (k,f,r):',out)
