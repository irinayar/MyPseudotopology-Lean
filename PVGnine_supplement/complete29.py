"""Two tests that search29.py does not lose tables.  Run it in the folder with the files pos_a_b_c.pkl.
1. Two cycles: all tables are listed by another program, which builds the six sites and the 29 patterns and tests the
   conditions as they stand in the article (rounded arithmetic, linear programs).  The lists must agree.
2. Every table with c-1 of the cycles of a table in the list for c cycles must be in the list for c-1 cycles."""
import itertools,os,pickle,sys
import numpy as np
from collections import Counter
from multiprocessing import Pool
from scipy.optimize import linprog
from search29 import canon
VAL={e:[(-1)**e*(-1 if (e*2+t)%3==0 else 1) for t in range(3)] for e in range(6)}; VAL[6]=[1,1,1]; VAL[7]=[-1,-1,-1]
def patterns(E,a):
    "sites x 29 matrix of signs; orbit j has the patterns obtained by turning all cycles"
    cols=[]
    for j in range(E.shape[1]):
        for t in range(3 if j<a else 1): cols.append([VAL[int(e)][(q+t)%3] for e in E[:,j] for q in range(3)])
    return np.array(cols).T
def fits(E,a):
    X=patterns(E,a); m,n=X.shape; C=X@X.T
    for i in range(m):
        for j in range(i):
            if C[i,j] not in (5,1,-3,3,-1,-5): return False
    S=lambda i,j:C[i,j]%4==1                                     # same part
    for i,j in itertools.permutations(range(m),2):
        if S(i,j) and C[i,j]==5 and any(C[i,k]!=C[j,k] for k in range(m) if k not in (i,j)): return False
    neg=lambda i,j:C[i,j] in (-3,-5)
    for i,j,k in itertools.combinations(range(m),3):
        if neg(i,j) and neg(i,k) and neg(j,k) and not (S(i,j) and S(i,k)): return False
    if np.linalg.eigvalsh(C-22.5*np.eye(m)+1.25*np.ones((m,m)))[0]<-1e-7: return False
    A=[np.ones(n)]; h=[170.]
    for i in range(m):
        for j in range(i): A.append(X[i]*X[j]); h.append(-10.)
    A=np.array(A,float); w=E.shape[1]; G=np.zeros((n,w)); q=0                  # equal weights in an orbit
    for j in range(w):
        for t in range(3 if j<a else 1): G[q,j]=1; q+=1
    B=np.c_[A@G,np.zeros(len(h))]; r=linprog(np.r_[np.zeros(w),-1],A_eq=B,b_eq=h,A_ub=np.c_[-np.eye(w),np.ones(w)],b_ub=np.zeros(w),bounds=[(None,8)]*w+[(None,None)],method='highs')
    if r.status!=0 or -r.fun<1e-7: return False
    Z=np.array([[(X[3*l:3*l+3,3*j]*np.exp(2j*np.pi*np.arange(3)/3)).sum()/2 for j in range(a)] for l in range(m//3)])
    return np.linalg.eigvalsh(8*Z@Z.conj().T-45*np.eye(m//3))[0]>-1e-6
def job(t):
    a,b,k,x=t; out=set(); n=0
    for y in itertools.combinations_with_replacement(range(8),k):
        for z in itertools.combinations_with_replacement((6,7),b):
            E=np.array([[0]*(a-k)+[6]*k+[6]*b,x+y+z],np.int8); n+=1
            k2=int((E[1,:a]>5).sum())
            if 4*k2-a+b in (-3,1,5) and k2<=k and fits(E,a): out.add(canon(E,a))
    return n,out
if __name__=='__main__':
    for a,b in ((7,8),(8,5),(9,2)):
        if len(sys.argv)>3 and (a,b)!=(int(sys.argv[2]),int(sys.argv[3])): continue
        J=[(a,b,k,x) for k in range(4) if 4*k-a+b in (-3,1,5) for x in itertools.combinations_with_replacement(range(8),a-k) if x[0] in (0,1,6,7)]
        with Pool(int(sys.argv[1])) as P: R=P.map(job,J,chunksize=8)
        D=set().union(*(d for n,d in R)); L={c:{canon(np.asarray(E),a) for E in pickle.load(open(f'pos_{a}_{b}_{c}.pkl','rb'))} for c in (2,3,4) if os.path.exists(f'pos_{a}_{b}_{c}.pkl')}
        D0={c for c in D}; print((a,b),'two cycles: tables tested',sum(n for n,d in R),'left',len(D),'in the list',len(L[2]),'only here',len(D-L[2]),'only in the list',len(L[2]-D),flush=True)
        for c in (3,4):
            if c not in L: continue
            T=pickle.load(open(f'pos_{a}_{b}_{c}.pkl','rb')); miss=sum(canon(np.delete(np.asarray(E),i,0),a) not in L[c-1] for E in T for i in range(c)); print((a,b),c,'cycles:',len(T)*c,'smaller tables, missing',miss,flush=True)
