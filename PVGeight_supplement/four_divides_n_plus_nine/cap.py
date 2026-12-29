# an upper bound for the weights: G - d x x^T >= 0 gives d <= 1/(x' G^+ x).  largest possible d_x over the balanced block patterns of the 20-site survivors
import sys,numpy as np; from itertools import product; from collections import Counter
from fractions import Fraction as F
n=int(sys.argv[1]);v=n//4
for t in map(int,sys.argv[2:]):
    for D,c in eval(open("fin%d_%d.txt"%(n,t)).read()):
        rep=[i for i in range(n) if all(D[i][j] for j in range(i))]; sz=[D[i].count(0) for i in rep]; m=len(rep)
        E=np.array([[D[i][j] for j in rep] for i in rep]); G=5+1/v-2.0*E
        w,U=np.linalg.eigh(G); 
        Y=np.array([(1,)+y for y in product((1,-1),repeat=m-1)]);Y=Y[(Y@np.array(sz))==0]
        if len(Y)==0: continue
        P=U[:,w>1e-8]; Z=Y@U[:,w<1e-8]; ok=(np.abs(Z)<1e-7).all(1); Y=Y[ok]
        if len(Y)==0: continue
        q=((Y@P)**2/w[w>1e-8]).sum(1); d=1/q
        from scipy.optimize import linprog
        ij=[(i,j) for i in range(m) for j in range(i,m)];A=np.array([Y[:,i]*Y[:,j] for i,j in ij],float);h=[G[i,j] for i,j in ij]
        r=linprog(np.zeros(len(Y)),A_eq=A,b_eq=h,bounds=(0,1),method="highs")
        if r.status==2: continue
        print("t",t,"sizes",[s for s,i in zip(sz,rep) if c[i]>0],[s for s,i in zip(sz,rep) if c[i]<0],"rank",(w>1e-8).sum(),"of",m,"patterns",len(Y),"caps",{str(F(x).limit_denominator(60)):k for x,k in Counter(np.round(d,9)).items()},"T/max",round((5+1/v)/d.max(),3),flush=True)
