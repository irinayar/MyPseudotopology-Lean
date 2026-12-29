# the structure on 20 sites with 16 single sites in A and two pairs in B: exact upper bound for the number of... lower bound for |X| by one linear inequality
import sys,numpy as np; from itertools import product; from fractions import Fraction as F
L=eval(open("fin20_3.txt").read())
for D,c in L:
    rep=[i for i in range(20) if all(D[i][j] for j in range(i))]
    if len(rep)!=18: continue
    sz=[D[i].count(0) for i in rep]
    if sorted(sz)!=[1]*16+[2,2]: continue
    E=np.array([[D[i][j] for j in rep] for i in rep]); G=5.2-2*E; w,U=np.linalg.eigh(G); print("sizes",sz,"eig",np.round(w,4))
    d4=[sum(1 for j in range(16) if E[i][j]==4) for i in range(16)]; print("degrees",d4)
    Y=np.array([(1,)+y for y in product((1,-1),repeat=17)],dtype=np.int8); Y=Y[(Y@np.array(sz))==0]; print(len(Y))
    Z=Y@U[:,w<1e-8]; Y=Y[(np.abs(Z)<1e-7).all(1)]; print("in the range",len(Y))
    q=((Y@U[:,w>1e-8])**2/w[w>1e-8]).sum(1); from collections import Counter; print("caps",Counter(np.round(1/q,6)))
    # parity vectors: b with b'Gb=5.2 : |b.x|=1 forced
    from scipy.optimize import linprog
    # maximise sum c_ij G_ij subject to x'Cx<=1 for all patterns: dual of minimal total number with d<=1 : min sum z, z>=d -> trivial; print LP feasibility
    ij=[(i,j) for i in range(18) for j in range(i,18)];A=np.array([Y[:,i].astype(int)*Y[:,j] for i,j in ij],float);h=[G[i,j] for i,j in ij]
    r=linprog(np.zeros(len(Y)),A_eq=A,b_eq=h,bounds=(0,1),method="highs"); print("LP",r.status,r.message)
