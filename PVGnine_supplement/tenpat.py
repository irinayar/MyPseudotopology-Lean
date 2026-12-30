"""Ten patterns with the probability 4/85: every other used pattern has less than (90/19)/170, but nineteen patterns need 90/170.
Step 1: designs.py lists all sets of nine column pairs with a given first pair (7524).  Step 2: the 7524 sets fall into the orbits of the row
permutations; five representatives and the orders of their groups account for all of them.  Step 3: all signs with balanced rows.
Step 4: for every balanced z with all products +-2 an integer certificate for v_z < 90/19."""
import itertools,math,time,sys
import numpy as np
from collections import Counter,defaultdict
from scipy.optimize import linprog
from multiprocessing import Pool
from designs import V,P
S=np.load('designs.npy')
def cols(s): return [c for q in s for c in P[q]]
def inv(c):
    A=V[c]; q={a:int(A[:,list(a)].prod(1).sum()) for a in itertools.combinations(range(10),4)}
    r=[tuple(sorted(v for a,v in q.items() if i in a)) for i in range(10)]
    return tuple(sorted(r)),tuple(sorted((tuple(sorted((r[i],r[j]))),tuple(sorted(v for a,v in q.items() if i in a and j in a))) for i,j in itertools.combinations(range(10),2)))
def aut(c):
    A=V[c].T; key=lambda B:Counter(map(bytes,(B*B[0]).T.astype(np.int8))); F=[None]+[key(A[:k]) for k in range(1,11)]; n=0; st=[[i] for i in range(10)]
    while st:
        p=st.pop()
        if key(A[p])!=F[len(p)]: continue
        if len(p)==10: n+=1; continue
        st+=[p+[i] for i in range(10) if i not in p]
    return n
def signs(c):
    A=V[c]; T=list(itertools.product((1,-1),repeat=9)); L=defaultdict(list)
    for s in T: L[tuple((np.array(s)@A[:9]).tolist())].append(s)
    return [q+s for s in T for q in L.get(tuple((-(np.array(s)@A[9:])).tolist()),[]) if q[0]==1]
def job(a):
    X,k=a; B=np.array([[1 if (i==0 or i in s) else -1 for i in range(18)] for s in map(set,itertools.combinations(range(1,18),8))],dtype=np.int64)
    Z=B[(abs(B@X.T)==2).all(1)]; iu=np.triu_indices(18,1); G=X.T@X; A=np.r_[(Z[:,iu[0]]*Z[:,iu[1]]).T,np.ones((1,len(Z)),int)]; b=np.r_[-10-8*G[iu],90]; bad=0; mx=0; Q=10**5
    # orbits are not used: every z gets its own certificate  y.A >= e_z,  y.b < 90/19 (all numbers divided by Q)
    for z in range(len(Z)):
        c=np.zeros(len(Z)); c[z]=1
        r=linprog(b.astype(float),A_ub=-A.T.astype(float),b_ub=-c,bounds=(None,None),method='highs')
        y=np.rint(r.x*Q).astype(np.int64); d=y@A-(Q*c).astype(np.int64); y[-1]+=max(0,-int(d.min())); assert (y@A>=(Q*c).astype(np.int64)).all()
        v=int(y@b); mx=max(mx,v); bad+=not 19*v<90*Q
    return k,len(Z),mx/Q,bad
if __name__=='__main__':
    R={}
    for s in S: R.setdefault(inv(cols(s)),[]).append(s)
    J=[]; tot=0
    for k,(i,v) in enumerate(R.items()):
        c=cols(v[0]); a=aut(c); tot+=math.factorial(10)//a; sg=signs(c); print('type',k,'solutions with the first pair',len(v),'automorphisms',a,'signs',len(sg),flush=True)
        for s in sg:
            X=(V[c]*np.array(s)[:,None]).T; assert (X@X.T==20*np.eye(10,dtype=int)-2).all() and not X.sum(1).any() and not X.sum(0).any(); J.append((X,k))
    print('labelled sets',tot,'must be',len(S)*len(P)//9,flush=True); assert 9*tot==len(S)*len(P)
    with Pool(14) as p: r=p.map(job,J,chunksize=1)
    for k in range(len(R)): q=[x for x in r if x[0]==k]; print('type',k,'numbers of z',sorted(Counter(x[1] for x in q).items()),'largest bound',max(x[2] for x in q),'failures',sum(x[3] for x in q))
