"""Three matrices of seven patterns with probability 4/85 (Proposition 1.22 (ii)): the last step.
Unit 1/170.  The deficit of a pattern with probability v is 8-v.  In a law with exactly 29 patterns some two sites
i,j have C_ij=-5.  Then exactly 12 patterns agree at i,j: six with (1,1) and six with (-1,-1), each six with total
deficit 8.  There are exactly four sites k for which exactly six patterns have x_i=x_j!=x_k, with total deficit 3;
for the other twelve k there are seven, with total deficit 11.  The patterns with x_i=x_j=x_k are then 6 with total
deficit 13, or 5 with total deficit 5.
The program lists, for every pair i,j, the possible six-pattern sets for each k, joins them for four sites k, and
tries to complete the result to 12 patterns.  It uses only lower bounds for the deficit of a pattern and of two
patterns together; these are multiples of 1/10000, and each is proved with fractions.  A set is rejected only by a
sum of such bounds, or by a linear combination that is checked with integers.
usage: minusfive.py processes [numbers of the matrices in types7.pkl]      (needs fewpat.py, types7.pkl)"""
import os,sys; os.environ['OPENBLAS_NUM_THREADS']='1'
ARG=sys.argv[1:]; sys.argv=['fewpat.py','7']
import pickle,itertools,time
import numpy as np
from fractions import Fraction as Fr
from collections import Counter
from multiprocessing import Pool
from scipy.optimize import linprog
from fewpat import matrix,B
SC=10**4; INF=99*SC
def inverse(M):
    n=len(M); A=[[Fr(int(x)) for x in r]+[Fr(int(i==j)) for j in range(n)] for i,r in enumerate(M)]
    for c in range(n):
        p=next(r for r in range(c,n) if A[r][c]!=0); A[c],A[p]=A[p],A[c]; q=A[c][c]; A[c]=[x/q for x in A[c]]
        for r in range(n):
            if r!=c and A[r][c]!=0: f=A[r][c]; A[r]=[x-f*y for x,y in zip(A[r],A[c])]
    return [r[n:] for r in A]
def bounds(X,Z):
    "integers dl[z], E[z,w]: the deficit of z is at least dl/SC, of z and w together at least E/SC"
    G=X.T@X; s=X.sum(0); D=np.zeros((19,19),int); D[0,0]=114; D[0,1:]=D[1:,0]=-8*s; D[1:,1:]=180*np.eye(18,dtype=int)-10-8*G
    T=np.zeros((19,18),int); T[0,0]=1; T[1,1:]=-1; T[2:,1:]=np.eye(17,dtype=int)    # u with sum 0
    R=T.T@D@T; W=inverse(R); den=1
    from math import lcm
    for r in W:
        for x in r: den=lcm(den,x.denominator)
    Wi=np.array([[int(x*den) for x in r] for r in W],dtype=object); Y=np.c_[np.ones(len(Z),int),Z]@T
    K=(Y.astype(object)@Wi)@Y.T.astype(object)     # v zz^T <= D  needs v*K[z,z]/den <= 1
    cap=[7 if (Z[a]@X.T>0).any() else 8 for a in range(len(Z))]; m=len(Z); assert all(int(k)>0 for k in np.diag(K))
    dl=np.array([max((8-c)*SC,8*SC-(den*SC)//int(K[a,a])-1) for a,c in enumerate(cap)])
    memo={}; E=np.zeros((m,m),int); GG=Z@Z.T
    for a in range(m):
        for b in range(a+1,m):
            if GG[a,b]==-18: E[a,b]=E[b,a]=INF; continue
            q=(int(K[a,a]),int(K[b,b]),int(K[a,b]),int(dl[a]),int(dl[b])) 
            if q[0]>q[1] or (q[0]==q[1] and q[3]>q[4]): q=(q[1],q[0],q[2],q[4],q[3])
            if q not in memo: memo[q]=pairbound(q,den)
            E[a,b]=E[b,a]=memo[q]
    np.fill_diagonal(E,INF); return dl,E
def pairbound(q,den):
    "a proved lower bound for the deficit of two patterns together"
    d,e,b=(Fr(x,den) for x in q[:3]); u1,u2=(8-Fr(x,SC) for x in q[3:]); base=q[3]+q[4]
    if b==0: return base
    fd,fe,fb=float(d),float(e),abs(float(b)); w=lambda v:min(float(u2),1/(fe+fb*fb/max(1/v-fd,1e-15)))
    lo,hi=1e-6,float(u1)
    for _ in range(80):                            # v+w(v) is concave
        x,y=lo+(hi-lo)/3,hi-(hi-lo)/3
        if x+w(x)<y+w(y): lo=x
        else: hi=y
    v=(lo+hi)/2; best=base
    for vv in (v,v*(1-1e-7),v*(1-1e-4)):           # for all r,t: v(rd+tb)^2+w(rb+te)^2 <= r^2 d+2rtb+t^2 e
        t=Fr((1/vv-fd)/float(b)).limit_denominator(10**7); A=(d+t*b)**2; C=(b+t*e)**2; N=d+2*t*b+t*t*e
        top=[]                                     # largest v+w with Av+Cw<=N, 0<=v<=u1, 0<=w<=u2: at a corner
        for x in (Fr(0),u1):
            if A*x<=N: top.append(x+(min(u2,(N-A*x)/C) if C else u2))
        for y in (Fr(0),u2):
            if C*y<=N: top.append(y+(min(u1,(N-C*y)/A) if A else u1))
        z=(16-max(top))*SC; best=max(best,z.numerator//z.denominator)
    return best
D={}
def data(t):
    if t not in D:
        f=f'bounds{t}.pkl'
        if os.path.exists(f): D[t]=pickle.load(open(f,'rb'))
        else:
            X=matrix(pickle.load(open('types7.pkl','rb'))[t]); Z=B[(abs(B@X.T)==2).all(1)]; Z=np.r_[Z,-Z]; D[t]=(X,Z)+bounds(X,Z); pickle.dump(D[t],open(f,'wb'))
    return D[t]
def over(dl,E,T,tot):
    "the deficit of the set T is certainly more than tot"
    n=len(T); return sum(int(dl[c]) for c in T)>tot*SC or n>1 and sum(int(E[a,b]) for a,b in itertools.combinations(T,2))>(n-1)*tot*SC
def family(dl,E,cand,L,tot):
    if L==0: return [()]
    if L<0: return []
    M=tot*SC; cand=sorted((int(c) for c in cand if dl[c]<=M),key=lambda c:dl[c]); out=[]
    def rec(ch,cs,s):
        r=L-len(ch)
        if r==0:
            if not over(dl,E,ch,tot): out.append(tuple(sorted(ch)))
            return
        for t,c in enumerate(cs):
            if s+r*dl[c]>M or len(cs)-t<r: break
            rec(ch+[c],[e for e in cs[t+1:] if E[c,e]<=M],s+dl[c])
    rec([],cand,0); return out
class Pair:
    def __init__(s,t,i,j):
        X,s.Z,s.dl,s.E=data(t); s.i,s.j=i,j; Z=s.Z; H=X[X[:,i]==X[:,j]]; s.h=len(H); s.eq=Z*Z[:,[i]]>0; s.ag=Z[:,i]==Z[:,j]
        s.ck=[k for k in range(18) if k not in (i,j)]; s.he={k:int((H[:,k]==H[:,i]).sum()) for k in s.ck}; s.hp={a:int((H[:,i]==a).sum()) for a in (1,-1)}
    def good(s,T,six):
        if len(T)>12-s.h or over(s.dl,s.E,T,16): return False
        for a in (1,-1):
            Q=[c for c in T if s.Z[c,s.i]==a]
            if len(Q)>6-s.hp[a] or over(s.dl,s.E,Q,8): return False
        for k in s.ck:
            l=(6,6,13,3) if k in six else (5,7,5,11) if len(six)==4 else (6,7,13,11)
            e=[c for c in T if s.eq[c,k]]; m=[c for c in T if not s.eq[c,k]]
            if s.he[k]+len(e)>l[0] or s.h-s.he[k]+len(m)>l[1] or over(s.dl,s.E,e,l[2]) or over(s.dl,s.E,m,l[3]): return False
        return True
    def rejected(s,T,K,whole=False):
        "integer proof that the light patterns T (part of, or all of, the light ones among the twelve) are impossible"
        n=len(T); rows=[];rhs=[];free=[]
        for a,b in itertools.combinations(range(n),2):
            r=[0]*n; r[a]=r[b]=1; rows.append(r); rhs.append(int(s.E[T[a],T[b]])); free.append(0)
        def tot(f,v): rows.append([-int(x) for x in f]); rhs.append(-v*SC); free.append(1)
        for a in (1,-1): tot([s.Z[c,s.i]==a for c in T],8)
        for k in s.ck: q=k in K; tot([s.eq[c,k] for c in T],13 if q else 5); tot([not s.eq[c,k] for c in T],3 if q else 11)
        A=np.array(rows); b=np.array(rhs); lo=np.array([int(s.dl[c]) for c in T])   # A w >= b, lo<=w<=8
        p=len(b); fr=np.array(free,bool)&whole; I=np.eye(p); g=np.c_[-A,-I]; h=-b/SC
        g=np.r_[g,np.c_[A[fr],-I[fr]]]; h=np.r_[h,b[fr]/SC]
        r=linprog(np.r_[np.zeros(n),np.ones(p)],A_ub=g,b_ub=h,bounds=[(l/SC,8) for l in lo]+[(0,None)]*p,method='highs')
        if r.status or r.fun<1e-4: return False
        y=-r.ineqlin.marginals; z=y[:p].copy(); z[fr]-=y[p:]; z=np.rint(z*10**6).astype(np.int64); z[~fr]=np.maximum(z[~fr],0)
        c=z@A; return int(z@b)>int(np.where(c>0,c*8*SC,c*lo).sum())     # no w can satisfy z.Aw >= z.b
def job(a):
    t,i,j=a; P=Pair(t,i,j); F={}
    for k in P.ck:
        f=family(P.dl,P.E,np.nonzero(P.ag&~P.eq[:,k])[0],6-(P.h-P.he[k]),3)
        if f: F[k]=f
    st=Counter()
    if len(F)<4: return a,st,[]
    N=[(k,frozenset(L)) for k in F for L in F[k] if P.good(L,{k})]; no={k:frozenset(np.nonzero(P.ag&~P.eq[:,k])[0].tolist()) for k in F}; adj=[set() for _ in N]
    for p,(k,L) in enumerate(N):
        for q in range(p):
            l,M=N[q]
            if l!=k and not (L&no[l])-M and not (M&no[k])-L and P.good(sorted(L|M),{k,l}): adj[p].add(q); adj[q].add(p)
    alive=set(range(len(N)))
    while 1:
        bad=[p for p in alive if len({N[q][0] for q in adj[p]&alive})<3]
        if not bad: break
        alive-=set(bad)
    sets=set()
    def rec(ch,cs,T):
        if len(ch)==4: sets.add((frozenset(N[p][0] for p in ch),tuple(sorted(T)))); return
        for p in sorted(cs):
            U=T|N[p][1]; six={N[q][0] for q in ch}|{N[p][0]}
            if len(ch)>=2 and not P.good(sorted(U),six): continue
            rec(ch+[p],{q for q in cs if q>p and q in adj[p] and N[q][0] not in six},U)
    rec([],alive,frozenset()); found=[]; st['sets']=len(sets); st['pairs']=1
    def fill(T,cand,K):
        r=12-P.h-len(T); st['steps']+=1; room={k:(6 if k in K else 5)-P.he[k]-sum(P.eq[c,k] for c in T) for k in P.ck}
        if any(v<0 or v>r for v in room.values()): return
        if r==0:
            if not P.rejected(T,K,True): found.append((sorted(K),T))
            return
        cs=[c for c in cand if all((room[k]>0 if P.eq[c,k] else room[k]<r) for k in P.ck) and all(P.E[c,e]<=16*SC for e in T)]
        cs=[c for c in cs if not P.rejected(T+[c],K)]
        k=min((k for k in P.ck if room[k]>0),key=lambda k:sum(P.eq[c,k] for c in cs)); on=[c for c in cs if P.eq[c,k]]; off=[c for c in cs if not P.eq[c,k]]
        for q,c in enumerate(on): fill(T+[c],on[q+1:]+off,K)
    ag=np.nonzero(P.ag)[0].tolist()
    for K,T in sets:
        T=list(T)
        if P.rejected(T,K): st['rejected at once']+=1; continue
        fill(T,[c for c in ag if c not in T and all(P.eq[c,k] for k in K)],K)
    return a,st,found
if __name__=='__main__':
    n=int(ARG[0]); L=list(map(int,ARG[1:])) or [204,216,218]; t0=time.time()
    with Pool(min(3,n)) as p:
        for t,d in zip(L,p.map(data,L,chunksize=1)): X,Z,dl,E=d; print('matrix',t,':',len(Z),'other patterns; bounds proved, smallest and largest for one pattern',dl.min()/SC,dl.max()/SC,flush=True)
    for t in L:
        t0=time.time(); S=Counter(); bad=[]
        with Pool(n) as p:
            for a,st,f in p.imap_unordered(job,[(t,i,j) for i,j in itertools.combinations(range(18),2)],chunksize=1): S+=st; bad+=[(a[1:],x) for x in f]
        print('matrix',t,': pairs of sites with four possible sites k:',S['pairs'],'; joined sets:',S['sets'],'; rejected at once:',S['rejected at once'],'; steps:',S['steps'],'; complete sets of twelve:',len(bad),'; seconds',round(time.time()-t0)); print('  ',('EXCLUDED' if not bad else 'NOT EXCLUDED '+str(bad[:3])),flush=True)
