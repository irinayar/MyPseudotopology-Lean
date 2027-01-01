# python four30_exact.py four30_8.json PROCESSES : the tables that four30.py leaves for eight moving orbits (six fixed classes)
# For every table: an upper bound u_e for the weight of each of the 64 possible fixed classes and a lower bound for the sum m of the weights of the fixed classes.
# If the six largest u_e have a smaller sum than m, then there is no law with six fixed classes. The multipliers come from linear programs in floating-point numbers;
# they are rounded to fractions, and the bounds are then calculated with integers, so every bound is valid whatever the multipliers are.
import json,sys
from multiprocessing import Pool
from four30_orbits import patterns
F=patterns(); CAP209={0:209*8,1:209*6,2:22*45,3:19*40} # 209 * (8, 6, 90/19, 40/11)
def system(T,X):
    k=len(T); A=[]; b=[]; xa=lambda t,a:-1 if t==a else 1
    def add(mv,fx,c): A.append(mv+fx); b.append(c)
    for a in (1,2,3): add([3*(t==a) for t in T],[int(e[0]==a) for e in F],45)
    add([3*(t==0) for t in T],[int(e[0]==0) for e in F],35)
    for q in range(7):
        g=1 if q<4 else 3
        if q<4: add([3*(abs(z)==3) for z in X[q]],[1]*64,35)
        for a in (1,2,3): add([g*xa(t,a)*z for t,z in zip(T,X[q])],[xa(e[0],a)*e[q+1] for e in F],-10)
        for j in range(q):
            if q<4: add([y*z for y,z in zip(X[q],X[j])],[3*e[q+1]*e[j+1] for e in F],-30)
            else: add([(1 if j<4 else 3)*y*z for y,z in zip(X[q],X[j])],[e[q+1]*e[j+1] for e in F],-10)
    return A,b
N=10**6
def bound(A,b,ub,c,y): # exact upper bound of N*209*c.v for A v = b, 0 <= v <= ub/209 ; y integers (multipliers times N)
    s=209*sum(p*q for p,q in zip(y,b))
    for i in range(len(ub)):
        d=N*c[i]-sum(y[r]*A[r][i] for r in range(len(b)))
        if d>0: s+=d*ub[i]
    return s
def job(a):
    import numpy as np
    from scipy.optimize import linprog
    t,X=a; T=sum(([i]*x for i,x in zip((1,2,3,0),t)),[]); k=len(T); A,b=system(T,X); An=np.array(A,float)
    ub=[CAP209[sum(abs(X[j][i])==3 for j in range(4))] for i in range(k)]+[209*8]*64
    def up(c):
        r=linprog(-np.array(c,float),A_eq=An,b_eq=b,bounds=[(0,u/209) for u in ub],method='highs')
        if r.status==2: return None
        return bound(A,b,ub,c,[int(round(-z*N)) for z in r.eqlin.marginals])
    u=[up([0]*k+[int(i==e) for i in range(64)]) for e in range(64)]; w=up([0]*k+[-1]*64)
    if None in u or w is None: return t,X,None,None
    return t,X,[z/(209*N) for z in sorted(u)[-6:]],-w/(209*N),sum(sorted(u)[-6:])<-w
if __name__=='__main__':
    L=[(K,X) for K,v in json.load(open(sys.argv[1])) for X in v]
    with Pool(int(sys.argv[2])) as q: R=q.map(job,L,chunksize=2)
    print('tables',len(L),'excluded',sum(bool(r[-1]) for r in R))
    print('over all tables: largest sum of six bounds',max(sum(r[2]) for r in R),'smallest lower bound for m',min(r[3] for r in R))
    D=sorted(R,key=lambda r:r[3]-sum(r[2]) if r[2] else 99)
    for r in D[:12]: print(r[0],'sum of the six largest bounds',round(sum(r[2]),3),'m at least',round(r[3],3),[round(z,3) for z in r[2]])
