# Laws with 18 patterns on 12 sites and with 22 patterns on 14 sites: checks for the proof
# that every such law has the known form.  Exact fractions.
import itertools
from fractions import Fraction as Fr
from collections import Counter
dot=lambda x,y:sum(a*b for a,b in zip(x,y))
bal=lambda n:[x for x in itertools.product((1,-1),repeat=n) if sum(x)==0]
splits=lambda x:sum(x[2*i]!=x[2*i+1] for i in range(len(x)//2))   # pairs are (0,1),(2,3),...
def quad(x,same,pair,other):
    n=len(x); return sum(x[i]*x[j]*(same if i==j else pair if i//2==j//2 else other) for i in range(n) for j in range(n))
# 1. the two quadratic forms, for all balanced patterns
t=Counter()
for x in bal(14):
    k=splits(x); assert k%2==1 and quad(x,22,2,-2)==392-16*k; t[k]+=1
print("14 sites: sum over the 22 patterns of (x.y)^2 is 392-16k; numbers of x by k:",dict(sorted(t.items())),"; 196+21*4 =",196+21*4,"gives k =",Fr(392-280,16))
t=Counter()
for x in bal(12):
    k=splits(x); assert k%2==0 and quad(x,Fr(10,3),Fr(10,3),Fr(-2,3))==96-16*k; t[k]+=1
print("12 sites: sum of d_y (x.y)^2 is 96-16k; numbers of x by k:",dict(sorted(t.items())),"; 6-k <= 10/3 leaves k =",[k for k in t if k>0 and 6-k<=Fr(10,3)])
# 2. possible inner products
print("inner products of balanced patterns, 12 sites:",sorted({dot(bal(12)[0],y) for y in bal(12)}),"14 sites:",sorted({dot(bal(14)[0],y) for y in bal(14)}))
M=Fr(3,44); w=lambda z:Fr(z*(z+4))
print("12 sites: E (x.X)(x.X+4) =",Fr(144,11),"= 192 M :",192*M==Fr(144,11),"; values of z(z+4):",{z:int(w(z)) for z in (8,4,0,-4,-8,-12)})
M=Fr(3,52); print("14 sites: 192 M + 4 = 196/13:",192*M+4==Fr(196,13))
# 3. the case k=4 for 12 sites: mu = 8-3b with 1 <= mu <= b
print("b, mu:",[(b,8-3*b) for b in range(1,5) if 1<=8-3*b<=b])
v=[y for y in bal(6) if all((y[2*i],y[2*i+1])!=(1,-1) for i in range(3))]
print("balanced v on three pairs without (+,-):",len(v),"; needed:",10-2)
# 4. the identities of the proof on the ten laws
import contextlib,io
buf=io.StringIO()
with contextlib.redirect_stdout(buf):
    a={};exec(open("twelve_form.py").read(),a); b={};exec(open("fourteen.py").read(),b)
L12=[a["law"](sorted(o,key=sorted)[0]) for o in a["oo"]]; L14=[b["law"](b["C0"],sorted(o,key=sorted)[0]) for o in b["o1"]]
for Ls,m,M,kk in ((L12,6,Fr(3,44),{0:10,6:8}),(L14,7,Fr(3,52),{1:14,7:8})):
    for L in Ls:
        r={tuple(x[i+s*m] for i in range(m) for s in (0,1)):p for x,p in L.items()}
        q={x:1-p/M for x,p in r.items()}; n=2*m
        W=Counter((i//2==j//2,sum(x[i]*x[j] for x in r),sum(q[x]*x[i]*x[j] for x in r)) for i,j in itertools.combinations(range(n),2))
        assert Counter(map(splits,r))==Counter(kk) and all(q[x]==0 for x in r if splits(x)>1)
    print(n,"sites:",len(Ls),"laws; (same pair, sum x_i x_j, sum q x_i x_j):",{(s,a_,str(c)):v for (s,a_,c),v in W.items()},"sum q =",sum(q.values()),"splits",dict(Counter(map(splits,r))))
