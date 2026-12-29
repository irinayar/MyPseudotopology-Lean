from fractions import Fraction as F
import itertools,random
# (1) uniqueness of w in the three block matrices, all 24310 balanced classes
def mat(bl,row):
    g=[]; 
    for t,n in enumerate(bl): g+= [t]*n
    C=[[0]*18 for _ in g]
    for i in range(18):
        for j in range(18):
            if i==j: continue
            a,b=sorted((g[i],g[j]))
            if row==1: v= {(1,1):4,(0,0):0,(2,2):0,(0,1):-4}.get((a,b),-2)
            else: v={(1,1):4,(3,3):4,(0,0):0,(2,2):0,(0,1):-4,(2,3):-4,(1,3):2}.get((a,b),-2)
            C[i][j]=v
    return C,g
for row,bl in ((1,(9,5,4)),(2,(7,3,6,2)),(3,(8,4,5,1))):
    C,g=mat(bl,row); assert all(sum(r)==-28 for r in C),[sum(r) for r in C]
    M=[[4*C[i][j]+5 for j in range(18)] for i in range(18)]; 
    T=list(itertools.combinations(range(18),3)); big=[]
    for pos in itertools.combinations(range(1,18),8):
        x=[-1]*18; x[0]=1
        for p in pos: x[p]=1
        for i,j,k in T:
            if 27+x[i]*x[j]*M[i][j]+x[i]*x[k]*M[i][k]+x[j]*x[k]*M[j][k]<=10: break
        else: big.append(x)
    print(row,'classes with u>5:',len(big),[ (x[0],[x[g.index(t)] for t in range(len(bl))]) for x in big])
# (2) loss formula for pins and the sharp example
for m in range(2,7):
    for D in itertools.product((0,1),repeat=m):
        K=sum(D); L=sum(F(1,2**i) for i in range(1,K+1))-sum(F(1,2**(i+1)) for i in range(m) if D[i]); pre=all(D[:K])
        assert L>=0 and (L==0)==pre and (pre or L>=F(1,2**(K+1)))
print('pins ok')
