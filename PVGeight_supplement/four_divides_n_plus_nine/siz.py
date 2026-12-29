# for each graph solve the row sums exactly: unknown sizes m_k, t, nu.  D m = (10 nu+2) with D the distances, sum_A m=2nu+2t, sum_B m=2nu-2t.
import sys; from fractions import Fraction as F
from collections import Counter
def solve(M):
    """null space of the integer matrix M (rows), exact"""
    M=[[F(x) for x in r] for r in M]; n=len(M[0]); piv=[]; r=0
    for c in range(n):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; q=M[r][c]; M[r]=[x/q for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0: q=M[i][c]; M[i]=[a-q*b for a,b in zip(M[i],M[r])]
        piv.append(c); r+=1
        if r==len(M): break
    return M[:r],piv
def dist(c,adj):
    n=len(adj); return [[0 if i==j else ((4 if adj[i]>>j&1 else 2) if c[i]==c[j] else (1 if adj[i]>>j&1 else 3)) for j in range(n)] for i in range(n)]
def family(c,adj):
    # unknowns: m_1..m_k, t | nu, 1   (as homogeneous vector (m,t,nu,1))
    n=len(adj);D=dist(c,adj); R=[D[i]+[0,-10,-2] for i in range(n)]
    R.append([1 if x>0 else 0 for x in c]+[-2,-2,0]); R.append([1 if x<0 else 0 for x in c]+[2,-2,0])
    return solve(R)
if __name__=="__main__":
    C=Counter(); keep=[]
    for line in open(sys.argv[1]):
        c,adj=eval(line); n=len(adj); R,p=family(c,adj)
        if n+2 in p: C["no solution"]+=1; continue
        free=[j for j in range(n+2) if j not in p]
        C["free parameters %d"%len(free)]+=1; keep.append((c,adj,free,R,p))
    print(dict(C)); print(len(keep))
    import pickle; pickle.dump(keep,open("keep.pkl","wb"))
