"""The six patterns of total probability 9/34 in Proposition 1.21 (iv).  Unit of probability: 1/170.
A law on 18 sites with exactly 29 patterns has sites i,j,k such that exactly six used patterns have x_i=x_j!=x_k, and these have
together the probability 45.  Every pattern has at most 8, so any r of the six have together at least 8r-3.

Part 1: the possible tables of products.  Write x.y = 4u-2 for two of the six patterns.  By hand, u is 1, 0 or -1.
Let f_x = (x.X+2)/4 for the random pattern X.  This is an integer, and for integers c_x, c the number F = sum c_x f_x - c is an integer
too, so F(F-1)/2 >= 0.  Its mean is known (E f_x = 1/2, E f_x f_y = (9u+4)/34, E f_x^2 = 49/34).  So
    sum_x v_x F(x)(F(x)-1)/2 <= 170 E[F(F-1)/2]          (sum over the r patterns),
where F(x) is known from the table.  A table is excluded if a combination of these inequalities (c_x in -1,0,1,2) and of v_x <= 8 with
integer multipliers >= 0 shows sum v_x < 8r-3.  The linear programs only propose the multipliers.  The tables with r+1 patterns
are extensions of the tables with r patterns that are left.
Part 2: the sets of patterns with these tables, up to permutations of the other 15 sites and of the patterns and up to a common sign.
The number of ordered r-tuples is counted in two ways: from the types with their automorphisms, and from the extensions.
usage: sixsets.py [processes]        output: the numbers, sixtables.txt and sixsets.npy"""
import os,sys; os.environ['OPENBLAS_NUM_THREADS']='1'
import itertools,time
import numpy as np
from math import factorial
from collections import Counter
from multiprocessing import Pool
from scipy.optimize import linprog
PA={r:np.array(list(itertools.permutations(range(r)))) for r in range(1,7)}
CO={r:np.array([c for c in itertools.product((-1,0,1,2),repeat=r) if any(c)],np.int64) for r in range(1,7)}
SC=10**6
def key(U):
    "the same number exactly for isomorphic tables"
    r=len(U); p=PA[r]; i,j=np.triu_indices(r,1); return int(((U[p[:,i],p[:,j]]+1)@(3**np.arange(len(i)))).min())
def cuts(U):
    "integers R,H: 2*sum_x R_x v_x <= H (both sides doubled)"
    r=len(U); C=CO[r]; F=U.copy(); np.fill_diagonal(F,5); E=9*F+4; np.fill_diagonal(E,49); q=((C@E)*C).sum(1); s=C.sum(1); V=C@F; R=[];H=[]
    c0=np.rint((s-1)/2).astype(np.int64)
    for d in (-1,0,1):
        c=c0+d; W=V-c[:,None]; R.append(W*(W-1)//2); H.append(5*q+170*(-c*s+c*(c+1)-0)-85*s)      # 340*E[F(F-1)/2] = 5q-170cs+170c^2-85s+170c
    return np.concatenate(R),np.concatenate(H)
def test(U):
    "(True, upper bound) if the table is excluded with integers, else (False, largest sum)"
    r=len(U); R,H=cuts(U); k=np.nonzero(R.sum(1)*16>H)[0]
    if not len(k): return False,8.*r
    R=R[k]; H=H[k]; s=linprog(-np.ones(r),A_ub=2*R,b_ub=H,bounds=[(0,8)]*r,method='highs')
    if s.status==0 and -s.fun>=8*r-3-1e-6: return False,-s.fun
    # sum w_c*2R_c + t >= SC*(1,...,1), t>=0  =>  SC*sum v <= sum w_c H_c + 8 sum t
    if s.status==0: w=np.rint(-s.ineqlin.marginals*SC).astype(np.int64)
    else: 
        q=linprog(np.r_[H,np.full(r,8.)],A_ub=-np.c_[2*R.T,np.eye(r)],b_ub=-np.ones(r),bounds=[(0,10)]*(len(H)+r),method='highs'); w=np.rint(q.x[:len(H)]*SC).astype(np.int64)
    w=np.maximum(w,0); a=[int(x) for x in 2*(w@R)]; b=sum(int(x)*int(y) for x,y in zip(w[w>0],H[w>0]))+8*sum(max(0,SC-x) for x in a)
    assert b<(8*r-3)*SC,(U,b/SC); return True,b/SC
def half(e):
    n=7 if e==1 else 8; return np.array([[e,e,-e]+[1 if i in s else -1 for i in range(15)] for s in map(set,itertools.combinations(range(15),n))],np.int64)
ALL=np.r_[half(1),half(-1)]
def canon(X):
    "canonical form, and the number of automorphisms (permutations of the 15 sites and of the patterns, common sign)"
    r=len(X); b=(X>0).astype(np.int64); pw=1<<np.arange(r); f=64**np.arange(8)[::-1]; T=[]
    for bb in (b,1-b): c=np.einsum('pri,r->pi',bb[PA[r]],pw); q=np.sort(c[:,3:],1); T.append(np.c_[c[:,0],q[:,:7]@f[1:],q[:,7:]@f])
    T=np.concatenate(T); T=T[np.lexsort(T.T[::-1])]; n=int((T==T[0]).all(1).sum())
    for m in Counter(map(tuple,X[:,3:].T.tolist())).values(): n*=factorial(m)
    return tuple(T[0].tolist()),n
TAB=None
def init(t): global TAB; TAB=t
def ext(X):
    r=len(X); G=(X@X.T+2)//4; np.fill_diagonal(G,0); p=ALL@X.T; ok=np.zeros(len(ALL),bool); V=np.zeros((r+1,r+1),np.int64); V[:r,:r]=G
    for w in itertools.product((1,0,-1),repeat=r):
        V[r,:r]=V[:r,r]=w
        if key(V) in TAB[r+1]: ok|=(p==4*np.array(w)-2).all(1)
    C=ALL[ok]; code=((X>0)*(2**np.arange(1,r+1))[:,None]).sum(0); s=np.c_[C[:,0],np.sort((C[:,3:]>0)+code[3:],1)]; _,i=np.unique(s,axis=0,return_index=True); out={}
    for c in C[i]: Y=np.r_[X,c[None]]; k,n=canon(Y); out.setdefault(k,(Y,n))
    return len(C),out
if __name__=='__main__':
    np_=int(sys.argv[1]) if len(sys.argv)>1 else 8; t0=time.time(); D={1:{key(np.zeros((1,1),np.int64)):(np.zeros((1,1),np.int64),8.)}}
    with Pool(np_) as p:
        for r in range(2,7):
            S={}
            for M,_ in D[r-1].values():
                for w in itertools.product((1,0,-1),repeat=r-1): U=np.zeros((r,r),np.int64); U[:-1,:-1]=M; U[-1,:-1]=U[:-1,-1]=w; S.setdefault(key(U),U)
            v=p.map(test,list(S.values()),chunksize=8); D[r]={k:(S[k],x) for k,(e,x) in zip(S,v) if not e}; ex=[x for e,x in v if e]
            print(r,'patterns:',len(S),'tables,',len(ex),'excluded'+(f' (largest proved bound {max(ex):.4f}, needed {8*r-3})' if ex else '')+',',len(D[r]),'left',flush=True)
    e=lambda U,a: ' '.join(f'{i+1}{j+1}' for i in range(6) for j in range(i+1,6) if U[i,j]==a) or '-'
    with open('sixtables.txt','w') as f:
        f.write('The tables that are left. Patterns 1..6. pairs with product 2 ; pairs with product -6 ; the other products are -2 ; largest sum found\n')
        for U,x in sorted(D[6].values(),key=lambda a:((a[0]==1).sum(),(a[0]==-1).sum())): f.write(f'{e(U,1)} ; {e(U,-1)} ; {x:.3f}\n')
    print('time',round(time.time()-t0),flush=True); TT={r:set(D[r]) for r in D}; L={k:(X,n) for X in (ALL[:1],) for k,n in (canon(X),)}
    G=2*factorial(15); assert sum(G//n for _,n in L.values())==len(ALL)
    with Pool(np_,init,(TT,)) as p:
        for r in range(2,7):
            S={}; tot=0; old=list(L.values())
            for (X,n),(c,o) in zip(old,p.imap(ext,[X for X,_ in old],chunksize=4)):
                assert G*factorial(r-1)%n==0; tot+=G*factorial(r-1)//n*c
                for k,y in o.items(): S.setdefault(k,y)
            L=S; cnt=sum(G*factorial(r)//n for _,n in L.values()); print(r,'patterns:',len(L),'types, ordered tuples',cnt,'and',tot,'equal' if cnt==tot else 'DIFFERENT','time',round(time.time()-t0),flush=True); assert cnt==tot
    A=np.array([X for X,_ in L.values()],np.int8); np.save('sixsets.npy',A); a=(A[:,:,0]>0).sum(1); print('patterns with x_i=1 (up to the common sign):',dict(sorted(Counter(np.minimum(a,6-a).tolist()).items())))
    B=A.astype(int); g=B@B.transpose(0,2,1); print('pairs with product 2:',dict(sorted(Counter(((g==2).sum((1,2))//2).tolist()).items())),' with product -6:',dict(sorted(Counter(((g==-6).sum((1,2))//2).tolist()).items())))
