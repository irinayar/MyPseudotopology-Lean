"""python six30_places.py six30_K.json K PROCESSES : second stage for symmetries of order 3 with six cycles. Writes places_K.pkl.
Input: a set F of fixed classes and the sums of the K moving orbits on the six cycles. For an orbit that is not constant on a cycle, pos in {0,1,2} is the
place of the odd entry. For two cycles i,j the sums z_d of v_o s_i s_j over the orbits with pos_j-pos_i=d must be equal: linear equations for the masses.
Unknown masses: K moving orbits and the classes in F, all positive. Linear programs in floating-point numbers only give multipliers. They are rounded to
fractions, and every bound is then calculated exactly, so it is valid for all multipliers."""
import json,sys,warnings
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog
UBT={2:Q(90,19),3:Q(6),4:Q(8),5:Q(8),6:Q(20,3)}
def rref(A):
    A=[r[:] for r in A]; r=0
    for c in range(len(A[0])-1):
        q=next((i for i in range(r,len(A)) if A[i][c]),None)
        if q is None: continue
        A[r],A[q]=A[q],A[r]; v=A[r][c]; A[r]=[a/v for a in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]: f=A[i][c]; A[i]=[a-f*b for a,b in zip(A[i],A[r])]
        r+=1
    return None if any(x[-1] for x in A[r:]) else A[:r]
def system(X,F):
    k=len(X[0]); A=[]
    for i in range(6):
        for j in range(i,6): A.append([Q(X[i][o]*X[j][o]) for o in range(k)]+[Q(3*e[i]*e[j]) for e in F]+[Q(150 if i==j else -30)])
    A.append([Q(3)]*k+[Q(1)]*len(F)+[Q(170)]); return A
def over(A,ub,c,y):
    """exact upper bound of c x for A x = b, 0 <= x <= ub, from multipliers y"""
    s=sum((a*r[-1] for a,r in zip(y,A)),Q(0))
    for i,u in enumerate(ub):
        d=c[i]-sum((a*r[i] for a,r in zip(y,A) if a and r[i]),Q(0))
        if d>0: s+=d*u
    return s
rnd=lambda m:[Q(float(a)).limit_denominator(5000) for a in m]
def ranges(A,ub,stat):
    """exact lower and upper bounds for all unknowns; None if an unknown cannot be positive or there is no solution"""
    n=len(ub)
    if len(A)==n:
        x=[r[-1] for r in A]; return [(v,v) for v in x] if all(0<v<=u for v,u in zip(x,ub)) else None
    M=np.array([[float(a) for a in r] for r in A]); B=[(0,float(u)) for u in ub]; R=[]
    for i in range(n):
        z=[]
        for s in (1,-1):
            c=[0]*n; c[i]=s; q=linprog([-a for a in c],A_eq=M[:,:-1],b_eq=M[:,-1],bounds=B,method='highs')
            if q.status==2: # no solution: multipliers from the program with slack variables
                m=len(A); q=linprog([0]*n+[1]*(2*m),A_eq=np.hstack([M[:,:-1],np.eye(m),-np.eye(m)]),b_eq=M[:,-1],bounds=B+[(0,None)]*(2*m),method='highs')
                if over(A,ub,[0]*n,[-a for a in rnd(q.eqlin.marginals)])<0: return None
                stat['no certificate']=stat.get('no certificate',0)+1; return [(Q(0),u) for u in ub]
            t=over(A,ub,c,[-a for a in rnd(q.eqlin.marginals)])
            if s==1 and t<=0: return None
            if s==1 and t<1e-6: stat['small bound']=stat.get('small bound',0)+1
            z.append(s*t)
        R.append((max(z[1],Q(0)),min(z[0],ub[i])))
        if R[-1][0]>R[-1][1]: return None
    return R
def solve(X,F,stat):
    k=len(X[0]); n=k+len(F); ub=[UBT[sum(abs(X[j][o])==1 for j in range(6))] for o in range(k)]+[Q(8)]*len(F)
    A=rref(system(X,F)); stat['tables']+=1
    R=None if A is None else ranges(A,ub,stat)
    if R is None: stat['no masses']+=1; return []
    nc=[[abs(X[j][o])==1 for j in range(6)] for o in range(k)]; out=[]
    def cycle(j,pos,A,R):
        if j==6: out.append(([p[:] for p in pos],A)); return
        O=[o for o in range(k) if nc[o][j]]; new=[o for o in O if not any(nc[o][:j])]; old=[o for o in O if o not in new]
        sols=[]; W=(2/3,-1/3); fl=[(float(l),float(h)) for l,h in R]
        def rem(t):
            a=np.zeros((j,3,2))
            for o in old[t:]:
                for i in range(j):
                    if nc[o][i]: c=[x*w*X[i][o]*X[j][o] for x in fl[o] for w in W]; a[i,:,0]+=min(c); a[i,:,1]+=max(c)
            return a
        RM=[rem(t) for t in range(len(old)+1)]
        def go(t,cur,p): # cur: bounds for z_d - (z_0+z_1+z_2)/3 for the cycles i<j
            z=cur+RM[t]
            if (z[:,:,0]>1e-6).any() or (z[:,:,1]<-1e-6).any(): return
            if t==len(old): sols.append(p); return
            o=old[t]; l,h=fl[o]
            for v in ((0,) if t==0 else (0,1,2)): # the places in cycle j are named such that the first old orbit has 0
                c=cur.copy()
                for i in range(j):
                    if nc[o][i]:
                        s=X[i][o]*X[j][o]; d=(v-pos[o][i])%3
                        for e in range(3): w=s*W[e!=d]; c[i,e,0]+=min(w*l,w*h); c[i,e,1]+=max(w*l,w*h)
                go(t+1,c,p+[v])
        go(0,np.zeros((j,3,2)),[])
        for p in sols:
            q=[x[:]+[None] for x in pos]
            for o in new: q[o][j]=0     # the first cycle on which the orbit is not constant: a choice of the class in the orbit
            for o,v in zip(old,p): q[o][j]=v
            B=[r[:] for r in A]
            for i in range(j):
                for e in (0,1):
                    r=[Q(0)]*(n+1)
                    for o in old:
                        if nc[o][i]: r[o]=Q(X[i][o]*X[j][o]*(2 if (q[o][j]-q[o][i])%3==e else -1))
                    if any(r): B.append(r)
            r=rref(B)
            if r is None: continue
            R2=R if len(r)==len(A) else ranges(r,ub,stat)
            if R2 is None: continue
            stat['cycle',j+1]=stat.get(('cycle',j+1),0)+1; cycle(j+1,q,r,R2)
    cycle(0,[[] for _ in range(k)],A,R); return out
def patterns(X,F,pos):
    """the 3k moving patterns and the patterns of the fixed classes"""
    P=[]
    for o in range(len(pos)):
        x=[]
        for j in range(6): s=X[j][o]; x+=[s//3]*3 if abs(s)==3 else [-s if t==pos[o][j] else s for t in range(3)]
        P+=[[x[3*j+(t+r)%3] for j in range(6) for t in range(3)] for r in range(3)]
    return P+[[a for a in e for _ in range(3)] for e in F]
def job(a): F,X=a; st={'tables':0,'no masses':0}; return F,X,solve(X,F,st),st
if __name__=='__main__':
    from multiprocessing import Pool; import time,pickle
    k=int(sys.argv[2]); T=json.load(open(sys.argv[1])); t0=time.time(); S={}; L=[]
    with Pool(int(sys.argv[3])) as q:
        for F,X,z,st in q.imap_unordered(job,T,chunksize=4):
            for a,b in st.items(): S[a]=S.get(a,0)+b
            L+=[(X,F,p,A) for p,A in z]
    print('moving orbits',k,S,'arrangements left',len(L),'free masses',sorted({k+len(F)-len(A) for _,F,_,A in L}),'%.0f s'%(time.time()-t0)); pickle.dump(L,open(f'places_{k}.pkl','wb'))
