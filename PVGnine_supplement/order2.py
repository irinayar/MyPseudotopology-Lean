"""Symmetries of order 2 of laws with 29 classes, with t = 1, 2, 3 transpositions.  Rounded linear programs, only a check.
Every pair x, sigma x of used classes has a type y in {0,1,-1}^t, up to sign.  For all possible numbers N of the pairs of
every type a linear program asks for weights W of the types (units 1/170) that satisfy the inequalities of the article.
The article proves by hand that t = 1 and t = 2 are impossible."""
import itertools,time
import numpy as np
from scipy.optimize import linprog
def setup(t_):
    global t,Y,m,n,G,cap,pr
    t=t_
    Y=[y for y in itertools.product((0,1,-1),repeat=t) if any(y) and [v for v in y if v][0]==1]; Y.sort(key=lambda y:-sum(map(abs,y))); Y=np.array(Y); m=len(Y); n=abs(Y).sum(1); G=Y@Y.T
    cap=np.array([2560*2/(324+(18-4*k)**2-8) for k in n]); pr=[(i,j) for i in range(t) for j in range(i)]
def lp(N):
    N=np.array(N); I=np.nonzero(N)[0]; k=len(I)
    if N.sum()>14: return False
    Aeq=[];beq=[]
    for i in range(t): Aeq.append(Y[I,i]**2.); beq.append(90.)
    for i,j in pr: Aeq.append(Y[I,i]*Y[I,j]*1.); beq.append(0.)
    Aub=[np.ones(k),-np.ones(k)]; bub=[170.,8.*(29-2*N.sum())-170.]
    for q,a in enumerate(I):
        r=np.zeros(k); odd=(G[a,I]%2==1); r-=4*N[a]*odd; r[q]+=(18-2*n[a])**2-4+(4 if n[a]%2 else 0); Aub.append(r); bub.append(N[a]*(2560.-360*n[a]))
    r=linprog(np.zeros(k),A_ub=np.array(Aub),b_ub=bub,A_eq=np.array(Aeq),b_eq=beq,bounds=[(1e-6,min(cap[a],16)*N[a]) for a in I],method='highs'); return r.status!=2
cnt=[0,0]; good=[]
def rec(q,N,c,g):
    if (c>8).any(): return
    if q==m:
        if (c<6).any() or max([abs(g[i,j]) for i,j in pr],default=0)>2: return
        if any((np.array(N)*cap)[Y[:,i]!=0].sum()<90-1e-9 for i in range(t)): return
        cnt[0]+=1
        if lp(N): cnt[1]+=1; good.append(tuple(N))
        return
    for x in range(9):
        c2=c+x*Y[q]**2
        if (c2>8).any(): break
        rec(q+1,N+[x],c2,g+x*np.outer(Y[q],Y[q]))
for t_ in (1,2):
    setup(t_); cnt[:]=[0,0]; good.clear(); rec(0,[],np.zeros(t,int),np.zeros((t,t),int)); print('t',t,'types',m,'number vectors',cnt[0],'possible',cnt[1],flush=True)
setup(3)
idx={tuple(y):i for i,y in enumerate(Y.tolist())}
def ix(v):
    v=tuple(v); f=[x for x in v if x][0]; return idx[tuple(f*x for x in v)]
SY=[]
for p in itertools.permutations(range(3)):
    for s in itertools.product((1,-1),repeat=3): SY.append([ix([s[i]*y[p[i]] for i in range(3)]) for y in Y.tolist()])
SY=np.array(SY); T3=[i for i in range(m) if n[i]==3]; PQ={}
for i,j in ((0,1),(0,2),(1,2)):
    v=[0]*3; v[i]=1;v[j]=1; w=v[:]; w[j]=-1; PQ[i,j]=(ix(v),ix(w))
S1=[ix([int(i==k) for i in range(3)]) for k in range(3)]; seen=set(); good=[]; tot=0; t0=time.time(); hist={}
for x in itertools.product(range(9),repeat=4):
    s=sum(x)
    if s>8: continue
    g=sum(x[a]*np.outer(Y[T3[a]],Y[T3[a]]) for a in range(4))
    opt=[[(p,q) for p in range(9-s) for q in range(9-s-p) if abs(p-q+g[i,j])<=2] for i,j in PQ]
    for (p,q) in opt[0]:
        for (u,v) in opt[1]:
            c0=s+p+q+u+v
            if c0>8: continue
            for (w,z) in opt[2]:
                c1=s+p+q+w+z; c2=s+u+v+w+z
                if max(c1,c2)>8: continue
                b=[160/11*s+160/13*(k-s) for k in (c0,c1,c2)]
                if any(b[k]+10*(8-(c0,c1,c2)[k])<90-1e-9 for k in range(3)): continue
                N=np.zeros(m,int); N[T3]=x; N[list(PQ[0,1])]=(p,q); N[list(PQ[0,2])]=(u,v); N[list(PQ[1,2])]=(w,z)
                for e in itertools.product(range(4),repeat=3):
                    cc=[c0+e[0],c1+e[1],c2+e[2]]
                    if any(k<6 or k>8 for k in cc) or any(b[k]+10*e[k]<90-1e-9 for k in range(3)): continue
                    M=N.copy(); M[S1]=e
                    if M.sum()>14: continue
                    k=max(map(tuple,M[SY].tolist()))
                    if k in seen: continue
                    seen.add(k); 
                    if lp(M): good.append(tuple(M.tolist())); 
print('t 3 number vectors up to symmetry',len(seen),'possible',len(good)); print('types',Y.tolist()); print('possible numbers',good)
