# independent: exact inverse of the 30x30 matrix Q+J by elimination, one x per orbit, no closed formula; also the (9,3) structure
import sys,itertools
from fractions import Fraction as F
from math import comb,lcm
def inv(A):
    n=len(A);A=[r[:]+[F(int(i==j)) for j in range(n)] for i,r in enumerate(A)]; piv=[]
    for i in range(n):
        d=A[i][i]; assert d>0; A[i]=[x/d for x in A[i]]     # positive pivots: Q+J positive definite
        for r in range(n):
            if r!=i and A[r][i]!=0: g=A[r][i];A[r]=[x-g*y for x,y in zip(A[r],A[i])]
    return [r[n:] for r in A]
def mats(c,blk):
    n=30; U=lambda x,y:int(x!=y and blk[x]==blk[y])
    C=[[40*(x==y)-2+c[x]*c[y]+4*U(x,y) for y in range(n)] for x in range(n)]
    Q=[[F(40,7)*(x==y)-F(6,7)+c[x]*c[y]+4*U(x,y) for y in range(n)] for x in range(n)]
    assert all(sum(r)==0 for r in C+Q) and all(C[i][i]==39 and Q[i][i]==F(41,7) for i in range(n))
    return C,Q,inv([[v+1 for v in r] for r in Q])
def q2(M,I): return sum(M[x][y] for x in I for y in I)
def struct(f):
    c=[];blk=[]
    for b,g in enumerate(f): c+=[1]*g+[-1]*(6-g); blk+=[b]*6
    C,Q,R=mats(c,blk); den=lcm(*[v.denominator for r in R for v in r]); R=[[int(v*den) for v in r] for r in R]
    sC=sum(q2(C,[i for i in range(30) if blk[i]==b]) for b in range(5)); sQ=sum(q2(Q,[i for i in range(30) if blk[i]==b]) for b in range(5))
    K=sum((2*g-6)**2 for g in f); assert sC==1440+K and sQ==F(4320,7)+K
    vals={};cnt=0
    # row vectors R*(block pattern) prepared per block option
    opts=[]
    for b,g in enumerate(f):
        o=[]
        for i in range(g+1):
            for j in range(7-g):
                v=[1]*i+[-1]*(g-i)+[1]*j+[-1]*(6-g-j); I=range(6*b,6*b+6)
                o.append((sum(v),v,comb(g,i)*comb(6-g,j),[sum(R[y][x]*w for x,w in zip(I,v)) for y in range(30)]))
        opts.append(o)
    cross=[[[[sum(o[3][6*b2+k]*p[1][k] for k in range(6)) for p in opts[b2]] for o in opts[b]] for b2 in range(5)] for b in range(5)]
    for ch in itertools.product(*[range(len(o)) for o in opts]):
        if sum(opts[b][ch[b]][0] for b in range(5)): continue
        m=1
        for b in range(5): m*=opts[b][ch[b]][2]
        cnt+=m
        if m==1:
            x=sum((opts[b][ch[b]][1] for b in range(5)),[])
            if x==c or x==[-v for v in c]: continue
        h=sum(cross[b][b2][ch[b]][ch[b2]] for b in range(5) for b2 in range(5)); vals[h]=vals.get(h,0)+m
    assert cnt==comb(30,15)
    lo=sorted(vals)[:3]
    print(f,"checks ok; largest 1/h:",[(str(F(den,h)),round(den/h,4),vals[h]//2) for h in lo],flush=True)
def nine():
    c=[1]*9+[-1]*21; blk=[0]*9+[1+i//3 for i in range(21)]; C,Q,R=mats(c,blk); A=range(9)
    assert q2(C,A)==567 and q2(Q,A)==351
    vals={};cnt=0
    for i in range(10):
        for t in itertools.product(range(4),repeat=7):
            if i+sum(t)!=15 or list(t)!=sorted(t): continue
            x=[1]*i+[-1]*(9-i)
            for k in t: x+=[1]*k+[-1]*(3-k)
            h=sum(R[a][b]*x[a]*x[b] for a in range(30) for b in range(30)); s=2*i-9; m=sum(k in(0,3) for k in t)
            assert h==F(1267,78)-F(49*m,36)-F(245*(s*s-1),3744); vals.setdefault(h,set()).add((abs(s),m)); cnt+=1
    lo=sorted(vals)[:3]; print("(9;3^7):",cnt,"orbits; largest 1/h:",[(str(1/h),round(float(1/h),4),vals[h]) for h in lo])
    p,q=1/lo[0],1/lo[1]; print("k >=",(351-567*q)/(81*(p-q)),float((351-567*q)/(81*(p-q))),"k <=",F(567-39,80))
if __name__=="__main__":
    from exact_a import run
    if sys.argv[1]=="nine": nine()
    else:
        fs=[f for f in itertools.combinations_with_replacement(range(6,-1,-1),5) if sum(f)==15]
        k,w=int(sys.argv[1]),int(sys.argv[2])
        if k==0: print(len(fs),"structures")
        for f in fs[k::w]: struct(f)
