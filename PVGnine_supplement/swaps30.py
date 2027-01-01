# Laws with exactly 30 classes on 18 sites and a symmetry sigma that exchanges exactly three pairs of sites.
# Unit 1/170.  An orbit {x, sigma x} has the type s, s_i = (x_i - x_i')/2 in {0,1,-1}, up to sign.  v = weight of ONE class of the orbit.
# m = weight of all fixed classes, f = their number, k = number of orbits, 2k + f = 30.
# Step 1: numbers of orbits for each type that splits two or three pairs; step 2: also for the types that split one pair;
# step 3: numbers of fixed classes in the four groups h (y_1=y_2=y_3), g_i (y_i differs from the two other values).
# Every exclusion has a certificate: integer multipliers that are tested with integers.  Needs numpy and scipy.
#   python swaps30.py PROCESSES
import os; os.environ['OPENBLAS_NUM_THREADS']='1'
import itertools, sys, time
import numpy as np
from scipy.optimize import linprog
from multiprocessing import Pool
T=sorted({max(s,tuple(-a for a in s)) for s in itertools.product((0,1,-1),repeat=3) if any(s)},key=lambda s:(sum(map(abs,s)),s))
size=[sum(map(abs,s)) for s in T]; nT=len(T); ONE=[i for i in range(nT) if size[i]==1]; MORE=[i for i in range(nT) if size[i]>1]
def wmin(s,t):       # least value of W(x,z)+W(x,sigma z); x.z - x.sigma z = 4 s.t, and both products are 2 modulo 4
    p=sum(a*b for a,b in zip(s,t)); return min((a*a-4+(a-4*p)**2-4)//32 for a in range(-38,39) if a%4==2)
w=[[wmin(s,t) for t in T] for s in T]; own=[10+((18-4*z)**2-4)//32 for z in size]        # W(x,x)+W(x,sigma x)
BIG=100              # all unknowns are between 0 and 100
def excluded(U,u,E,e):
    """True if 0<=x<=100, Ux<=u, Ex=e has no solution; proved with integer multipliers"""
    U=np.array(U,dtype=np.int64).reshape(-1,len(E[0])); E=np.array(E,dtype=np.int64); M=np.vstack([U,E]); b=np.array(list(u)+list(e),dtype=np.int64); a,n=len(U),M.shape[1]; r=len(b)
    I=np.eye(r); A=np.hstack([M,I[:,:a],I,-I]); c=np.concatenate([np.zeros(n+a),np.ones(2*r)])
    x=linprog(c,A_eq=A,b_eq=b,bounds=[(0,BIG)]*n+[(0,None)]*(a+2*r),method='highs')
    assert x.status==0
    if x.fun<1e-7: return False
    y=-x.eqlin.marginals; y=np.rint(y/np.abs(y).max()*2**24).astype(np.int64); y[:a]=np.maximum(y[:a],0)
    if int(np.minimum(y@M,0).sum())*BIG-int(y@b)>0: return True
    raise ArithmeticError('no certificate')
# ---------------------------------------------------------------- step 1
def moments(types,extra):         # equations for the weights v of the given types, then m, then `extra` zeros
    Z=[0]*extra; E=[[2*abs(T[t][j]) for t in types]+[0]+Z for j in range(3)]+[[T[t][i]*T[t][j] for t in types]+[0]+Z for i,j in ((0,1),(0,2),(1,2))]
    return E+[[2]*len(types)+[1]+Z],[90]*3+[0]*3+[170]
def job1(n):                      # unknowns: sum of v over the orbits of each type, and m
    N=dict(zip(MORE,n)); U=[];u=[]
    for i in MORE:
        if N[i]: U.append([N[i]*w[i][j]+(own[i]-w[i][i] if i==j else 0) for j in range(nT)]+[0]); u.append(80*N[i])
        else: U.append([int(j==i) for j in range(nT)]+[0]); u.append(0)
    # number of classes >= 2*sum(n) + (2/5)*(weight of types that split one pair) + m/8, because there v<=5 and v<=8
    U.append([16*(i in ONE) for i in range(nT)]+[5]); u.append(40*(30-2*sum(n)))
    return None if excluded(U,u,*moments(range(nT),0)) else n
def act(pm,sg): return [T.index(max(t,tuple(-a for a in t))) for s in T for t in [tuple(sg[i]*s[pm[i]] for i in range(3))]]
SYM=[act(pm,sg) for pm in itertools.permutations(range(3)) for sg in itertools.product((1,-1),repeat=3)]
def counts():
    G=sorted({tuple(MORE.index(g[i]) for i in MORE) for g in SYM})
    def rec(p,left):
        if p==0: yield ()
        else:
            for a in range(left+1):
                for r in rec(p-1,left-a): yield (a,)+r
    for n in rec(len(MORE),15):
        if all(tuple(n[i] for i in g)<=n for g in G): yield n
# ---------------------------------------------------------------- step 2
def orbits(v): return [t for t in range(nT) for _ in range(v[t])]
def rows(O): return [[own[s] if a==b else w[s][t] for b,t in enumerate(O)] for a,s in enumerate(O)]
def job2(v):
    O=orbits(v); k=len(O); f=30-2*k; E,e=moments(O,0); U=[r+[0] for r in rows(O)]+[[0]*k+[1]]
    return None if excluded(U,[80]*k+[8*f],E,e) else v
# ---------------------------------------------------------------- step 3
def job3(a):
    v,g=a; O=orbits(v); k=len(O); one=[i for i in range(k) if size[O[i]]==1]
    for sg in itertools.product((1,-1),repeat=len(one)):       # product of the two values y_i y_j for an orbit that splits only the third pair
        E,e=moments(O,4); E.append([0]*k+[-1]+[1]*4); e.append(0)
        for i,j,l in ((0,1,2),(0,2,1),(1,2,0)):                # sum of v y_i y_j over all classes is -10
            r=[0]*(k+1)+[1]*4; r[k+2+i]=r[k+2+j]=-1
            for o,t in zip(one,sg):
                if T[O[o]][l]: r[o]=2*t
            E.append(r); e.append(-10)
        U=[r+[0]*5 for r in rows(O)]+[[0]*(k+1)+[int(i==j) for j in range(4)] for i in range(4)]
        if not excluded(U,[80]*k+[8*c for c in g],E,e): return a
def sizes(f): return [(f-sum(c),)+c for c in itertools.product(range(f+1),repeat=3) if sum(c)<=f]
if __name__=='__main__':
    t0=time.time(); NP=int(sys.argv[1]) if len(sys.argv)>1 else 4
    print('types',[(T[i],own[i]) for i in range(nT)]); print('least W sums for |s.t|=0,1,2,3:',[wmin((1,1,1),t) for t in ((1,-1,0),(1,0,0),(1,1,0),(1,1,1))])
    with Pool(NP) as P:
        L=list(counts()); print('step 1: lists of numbers',len(L),flush=True)
        A=[n for n in P.imap(job1,L,chunksize=100) if n]; print('   left',len(A),round(time.time()-t0),'s',flush=True)
        B=set()
        for n in A:
            for s in itertools.product(range(16-sum(n)),repeat=3):
                if sum(n)+sum(s)<=15:
                    v=[0]*nT
                    for i,c in zip(MORE+ONE,n+s): v[i]=c
                    B.add(max(tuple(v[i] for i in g) for g in SYM))
        B=sorted(B); print('step 2: lists',len(B),flush=True); C=[v for v in P.imap(job2,B,chunksize=10) if v]; print('   left',len(C),round(time.time()-t0),'s',flush=True)
        J=[(v,g) for v in C for g in sizes(30-2*sum(v))]; print('step 3: lists with group sizes',len(J),flush=True)
        D=[a for a in P.imap(job3,J,chunksize=10) if a]
    out={}
    for v,g in D: out.setdefault(v,[]).append(g)
    print('   left',len(D),'for',len(out),'patterns',round(time.time()-t0),'s')
    for v,g in out.items(): print({str(T[i]):v[i] for i in range(nT) if v[i]},'k',sum(v),'f',30-2*sum(v)); print('     (h,g1,g2,g3)',sorted(g))
