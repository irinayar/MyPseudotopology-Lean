# exact: the weights are unique.  S = the 22 classes; (1) their matrices yy' are linearly independent (rank mod p); (2) G is the combination of them with
# weights 1/5 (21 times) and 1 (once); (3) an integer symmetric C has y'Cy=0 on S and y'Cy>0 for every other allowed class.  Then <C,G>=0 forces weight 0 outside S.
import sys,numpy as np; sys.path.insert(0,"."); from scipy.optimize import linprog; from fractions import Fraction as F
from fina import pats
def rref(M):
    M=[[F(int(x)) for x in r] for r in M]; p=[]; r=0
    for c in range(len(M[0])):
        i=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if i is None: continue
        M[r],M[i]=M[i],M[r]; q=M[r][c]; M[r]=[x/q for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0: q=M[i][c]; M[i]=[x-q*y for x,y in zip(M[i],M[r])]
        p.append(c); r+=1
        if r==len(M): break
    return M[:r],p
L=[eval(l[l.index("((1"):]) for l in open("open6.txt")]
for c,adj,v in L:
    k=len(adj); G,Y,rk=pats(c,adj,v); N=len(Y); ij=[(i,j) for i in range(k) for j in range(i,k)]
    A=np.array([Y[:,i]*Y[:,j] for i,j in ij]).T.astype(np.int64); h=np.array([int(G[i,j]) for i,j in ij])
    r=linprog(np.zeros(N),A_eq=A.T.astype(float),b_eq=h/v,bounds=(0,None),method="highs-ds"); S=[x for x in range(N) if r.x[x]>1e-6]
    d5=np.rint(r.x*5).astype(np.int64); assert (d5@A*v==5*h).all(); assert sorted(d5[S])==[1]*21+[5]
    R,p=rref(A[S]); assert len(p)==len(S)==22
    free=[c_ for c_ in range(len(ij)) if c_ not in p]; B=[]
    for f in free:
        w=[F(0)]*len(ij); w[f]=F(1)
        for row,c_ in zip(R,p): w[c_]=-row[f]
        B.append(w)
    from math import lcm
    q=lcm(*[x.denominator for w in B for x in w]); B=np.array([[int(x*q) for x in w] for w in B]); out=[x for x in range(N) if x not in S]
    V=(A[out]@B.T); n=len(B); W=V.astype(float)/abs(V).max()
    r=linprog(np.r_[np.zeros(n),-1],A_ub=np.c_[-W,np.ones(len(out))],b_ub=np.zeros(len(out)),bounds=[(-1,1)]*n+[(0,1)],method="highs")
    done=False
    for Q in (1,2,3,4,6,12,60,1000,10**5):
        z=np.rint(r.x[:n]*Q).astype(np.int64); C=z@B
        if (A[S]@C==0).all() and (A[out]@C>0).all(): done=True; break
    print("blocks",k,"classes",N,"unique weights:",done,"scale",Q,"classes used",len(S),"allowed",2*v+6)
