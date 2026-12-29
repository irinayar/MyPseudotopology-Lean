# last step for a graph with its nu, without the sizes: sign vectors x on the blocks orthogonal to the null space of G (exact),
# G = sum d_x x x^T with 0<=d<=2.  Then the number of patterns with d>0.  If some block has 2 sites it is at most 2nu+6.
import sys,numpy as np; sys.path.insert(0,"."); from itertools import product; from collections import Counter,defaultdict
from fractions import Fraction as F; from multiprocessing import Pool
from scipy.optimize import linprog,milp,LinearConstraint,Bounds
from siz import dist,solve
def pats(c,adj,v):
    k=len(adj); D=dist(c,adj); G=[[5*v+1-2*v*D[i][j] for j in range(k)] for i in range(k)]   # nu*G, integers
    R,p=solve(G); free=[j for j in range(k) if j not in p]; N=[]
    for f in free:
        z=[F(0)]*k; z[f]=F(1)
        for r,q in zip(R,p): z[q]=-r[f]
        import math; l=math.lcm(*[x.denominator for x in z]); N.append([int(x*l) for x in z])
    Y=np.array([(1,)+y for y in product((1,-1),repeat=k-1)],dtype=np.int64)
    for z in N: Y=Y[(Y@np.array(z))==0]
    return np.array(G),Y,len(p)
def one(a):
    c,adj,v=a; k=len(adj); G,Y,rk=pats(c,adj,v); N=len(Y); inf=(len(adj),v,rk,N)
    if N==0: return "no sign vectors",inf,None
    ij=[(i,j) for i in range(k) for j in range(i,k)]; A=np.array([Y[:,i]*Y[:,j] for i,j in ij],float); h=np.array([G[i,j]/v for i,j in ij])
    r=linprog(np.zeros(N),A_eq=A,b_eq=h,bounds=(0,2),method="highs")
    if r.status==2: return "no weights 0<=d<=2",inf,None
    if r.status!=0: return "LP ?",inf,None
    # drop dependent rows is left to the solver
    r=milp(np.r_[np.zeros(N),np.ones(N)],constraints=[LinearConstraint(np.hstack([A,0*A]),h-1e-9,h+1e-9),LinearConstraint(np.hstack([np.eye(N),-np.eye(N)]),-np.inf,0)],integrality=np.r_[np.zeros(N),np.ones(N)],bounds=Bounds(0,2),options={"time_limit":60})
    al=2*v+6
    return ("too many patterns" if r.status==0 and r.fun>al+.5 else "OPEN"),inf,(r.status,r.fun,r.mip_dual_bound,al)
if __name__=="__main__":
    K=eval(open(sys.argv[1]).read()); C=defaultdict(Counter); O=[]
    with Pool(int(sys.argv[2])) as p:
        for a,(s,inf,x) in zip(K,p.imap(one,K)):
            C[a[2]][s]+=1
            if x: C[a[2]][(s,x)]+=1
            if s in("OPEN","LP ?"): O.append(a); print(s,inf,x,a,flush=True)
    for v in sorted(C): print("n",4*v,dict(C[v]))
    open(sys.argv[3],"w").write(repr(O))
