"separate check of the structures found: whole 18x18 matrix, integers; positive semidefinite by exact elimination with fractions"
import json,sys,itertools
from fractions import Fraction as Fr
def psd(M):
    M=[[Fr(int(x)) for x in r] for r in M]; n=len(M)
    for k in range(n):
        if M[k][k]<0: return False
        if M[k][k]==0:
            if any(M[k][j]!=0 for j in range(k,n)): return False
            continue
        for i in range(k+1,n):
            f=M[i][k]/M[k][k]
            if f:
                for j in range(k,n): M[i][j]-=f*M[k][j]
    return True
def expand(o):
    d,p,X=o; part=[]; bl=[]
    for q,(t,s) in enumerate(p): part+=[t]*s; bl+=[q]*s
    n=len(part); assert n==18 and sum(part)==9+d
    return [[29 if i==j else 5 if bl[i]==bl[j] else (1 if part[i]==part[j] else -1)+4*X[bl[i]][bl[j]] for j in range(n)] for i in range(n)]
def good(C):
    n=18
    if any(sum(r) for r in C): return 'row'
    for i,j,k in itertools.combinations(range(n),3):
        a,b,c=C[i][j],C[i][k],C[j][k]
        if (29+a+b+c)%4 or min(29+a+b+c-20,29+a-b-c-24,29-a+b-c-24,29-a-b+c-24)<0: return 'triple'
    return True if psd([[4*C[i][j]+5-90*(i==j) for j in range(n)] for i in range(n)]) else 'psd'
if __name__=="__main__":
    import random,collections; random.seed(0)
    for f in sys.argv[2:]:
        D=json.load(open(f)); L,un=D['structures'],D['unfinished']; T=random.sample(L,min(len(L),int(sys.argv[1]))); print(f,len(L),'checked',len(T),collections.Counter(good(expand(o)) for o in T),'unfinished',len(un))
