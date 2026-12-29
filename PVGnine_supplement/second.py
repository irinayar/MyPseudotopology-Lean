"""A second program for the whole last step (all heavy sets of the matrices left).  Written separately from heavysets7.py:
sets from indep.py (symmetry is used only for matrices with more than 2000 sets, by a different method), one linear program with the conditions of the article in floating-point arithmetic,
and for the sets that remain the linear program with separate unknowns for all other classes, without symmetry. The dual solution gives
a lower bound for the total error of every choice of the unknowns. The set is excluded if this bound is greater than 0.01.
No exact confirmation here; it is a check of the programming, not a proof.
Usage: python second.py FOLDER matrices(comma separated or all) workers"""
import os,sys; os.environ["OPENBLAS_NUM_THREADS"]="1"
import json,itertools,collections,time
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
import indep
from indep import ALL
from sixtriples import matrix
class Mat:
    def __init__(s,C):
        s.C=C=np.array(C,dtype=np.int64); s.M=M=4*C-90*np.eye(18,dtype=np.int64)+5
        T=[(i,j,k,a,b) for i,j,k in itertools.combinations(range(18),3) for a in (1,-1) for b in (1,-1)]; s.T=T
        s.B=np.array([27+a*M[i,j]+b*M[i,k]+a*b*M[j,k] for i,j,k,a,b in T])/2; s.K=np.array([28+a*C[i,j]+b*C[i,k]+a*b*C[j,k] for i,j,k,a,b in T])//4
        s.t=(np.einsum('ij,jk,ik->i',ALL,C,ALL)-432)//32
        s.u=np.full(len(ALL),8.)
        for (i,j,k,a,b),B in zip(T,s.B):
            if B<8: m=(ALL[:,i]*ALL[:,j]==a)&(ALL[:,i]*ALL[:,k]==b); s.u[m]=np.minimum(s.u[m],B)
        s.delta=18-int(np.linalg.matrix_rank(C-24.*np.eye(18),tol=1e-6)); s.pool2=[]; s.pool3=[]
        s.J=np.array([(i,j,k) for i,j,k,_,_ in T]); s.ab=np.array([(a,b) for *_,a,b in T])
    def inside(s,x):
        "0/1 matrix: patterns times classes"
        Y=ALL[x]; return ((Y[:,s.J[:,0]]*Y[:,s.J[:,1]]==s.ab[:,0])&(Y[:,s.J[:,0]]*Y[:,s.J[:,2]]==s.ab[:,1])).T
    def rows(s,Z):
        "inequalities A (e,l) <= b"
        n=len(Z); Y=ALL[Z]; big=s.u[Z]>5; W=((Y@Y.T)**2-4)//32; np.fill_diagonal(W,0); r=s.t[Z]-W.sum(1); In=s.inside(Z).astype(float); O=np.zeros((len(In),n)); A=[]; b=[]
        h=In.sum(1); assert (h<=s.K).all()
        A+=[np.hstack([In,O]),np.hstack([-In,O])]; b+=[s.B-3*h,-(s.B-3*s.K)]
        out=np.ones(len(ALL),bool); out[Z]=False; WA=((ALL[out]@Y[big].T)**2-4)//32 if big.any() else np.zeros((out.sum(),1),int)
        five=not (s.t[out]==WA.sum(1)).any()
        I=np.eye(n); E=np.zeros((n,n)); c=np.where(big,7.7 if five else 8.,7.5)*r; cl=np.where(big,0,.2)
        A.append(np.hstack([-W-10*I,2.5*I])); b.append(30-5*W.sum(1)-5*r)
        A.append(np.hstack([10*I+W,-np.diag(cl)])); b.append(5*W.sum(1)+c-30)
        A.append(np.r_[np.zeros(n),-np.ones(n)][None]); b.append([-s.delta]); A.append(np.r_[-np.ones(n),2.5*np.ones(n)][None]); b.append([30])
        return np.vstack(A),np.concatenate(b),[(0,5 if g else 2) for g in big]+[(0,0 if g and five else int(q)) for g,q in zip(big,r)]
    def cuts(s,Z):
        "the matrix conditions with the vectors found so far, as rows (e only) and right sides"
        Y=ALL[Z].astype(float); A=[];b=[]
        if s.pool2: V=np.array(s.pool2); q=(V@Y.T)**2; A.append(q); b.append(2*np.einsum('ij,jk,ik->i',V,s.M,V)-3*q.sum(1))
        if s.pool3: V=np.array(s.pool3); q=(V@Y.T)**2; A.append(-q); b.append(np.einsum('ij,jk,ik->i',V,3*s.C-2*s.M,V))
        return (np.vstack(A),np.concatenate(b)) if A else (np.zeros((0,len(Z))),np.zeros(0))
    def feasible(s,Z,goal=None):
        "None if the linear program has no solution, otherwise a solution that satisfies the matrix conditions up to 1e-6"
        Z=np.array(Z); A,b,bd=s.rows(Z); n=len(Z)
        if any(lo>hi for lo,hi in bd): return None
        keep=(np.maximum(A,0)@[h for _,h in bd]+np.minimum(A,0)@[l for l,_ in bd])>b-1e-9; A,b=A[keep],b[keep]; Y=ALL[Z]; f=np.zeros(2*n) if goal is None else goal
        PA,Pb=s.cuts(Z)
        lowest=np.minimum(PA,0)@[h for _,h in bd[:n]]          # smallest value of the row for 0<=e<=h
        if (lowest>Pb+1e-6).any(): return None
        while 1:
            r=linprog(f,A,b,bounds=bd,method='highs')
            if r.status==2: return None
            assert r.status==0,r.message
            e=r.x[:n]; v=PA@e-Pb; top=np.argsort(-v)[:15]; top=top[v[top]>1e-7]
            if not len(top):
                m2,m3=len(s.pool2),len(s.pool3)
                for F,pool in ((2*s.M-(Y.T*(3+e))@Y,s.pool2),(3*s.C-2*s.M+(Y.T*e)@Y,s.pool3)):
                    w,V=np.linalg.eigh(F)
                    for q in range(2):
                        if w[q]<-1e-6: pool.append(V[:,q])
                if (m2,m3)==(len(s.pool2),len(s.pool3)): return r
                a2,a3=s.pool2,s.pool3; s.pool2,s.pool3=a2[m2:],a3[m3:]; NA,Nb=s.cuts(Z); s.pool2,s.pool3=a2,a3
                PA=np.vstack([PA,NA]); Pb=np.concatenate([Pb,Nb]); top=np.arange(len(Pb)-len(Nb),len(Pb))
            A=np.vstack([A,np.hstack([PA[top],np.zeros((len(top),n))])]); b=np.concatenate([b,Pb[top]])
    def full(s,Z):
        "the linear program of the article with unknowns a,b,c,d for every other class; True if it has no solution"
        Z=np.array(Z); n=len(Z); lo=np.zeros(n); hi=np.zeros(n)
        for q in range(n):
            g=np.zeros(2*n); g[q]=1; u=s.feasible(Z,g); g[q]=-1; v=s.feasible(Z,g)
            if u is None or v is None: return True,'first program',0,0      # vectors found later exclude Z already here
            lo[q]=max(0,u.x[q]-1e-6); hi[q]=v.x[q]+1e-6
        Y=ALL[Z]; big=s.u[Z]>5; hi=np.minimum(hi,np.where(big,5,2)); In=s.inside(Z); used=In@(3+lo); room=s.B-used; full_=In.sum(1)>=s.K
        W=((ALL@Y.T)**2-4)//32; r=s.t-W.sum(1); lam=(5*r+W@(5-hi))/10; mu=np.full(len(ALL),3.); ok=np.ones(len(ALL),bool); ok[Z]=False
        ok&=r>=0; c0=np.where(ok)[0]
        for a in range(0,len(c0),2000):
            c=c0[a:a+2000]; P=s.inside(c); ok[c]&=~P[full_].any(0); mu[c]=np.minimum(3,np.where(P,room[:,None],99).min(0))
        ok&=(lam<=mu+1e-9)&(lam<3); y=np.where(ok)[0]; sm=np.where(ok&(r==0)&(lam<=.5+1e-9)&(W[:,~big].sum(1)<=1))[0]
        c=np.r_[y,y,sm,sm]; w=np.r_[lam[y],mu[y],lam[sm],np.full(len(sm),.5)]; iu=np.triu_indices(18,1); G=(ALL[c][:,iu[0]]*ALL[c][:,iu[1]]).T
        N=len(c); R1=(s.C-Y.T@Y)[iu]; R2=(2*s.M-3*Y.T@Y)[iu]; Ye=(Y[:,iu[0]]*Y[:,iu[1]]).T
        WZ=W[Z].copy(); np.fill_diagonal(WZ,0); WC=W[c].T
        Aeq=np.vstack([np.hstack([G,np.zeros((len(G),n))]),np.hstack([G*w,Ye]),np.r_[np.ones(N),np.zeros(n)][None],np.r_[w,np.ones(n)][None],np.hstack([WC,np.zeros((n,n))]),np.hstack([WC*(8-w),-WZ-10*np.eye(n)])])
        beq=np.concatenate([R1,R2,[28-n],[54-3*n],s.t[Z]-WZ.sum(1),30-5*WZ.sum(1)])
        Au=-np.r_[np.zeros(2*len(y)),np.ones(2*len(sm)),np.zeros(n)][None]
        # smallest total error in these conditions; columns are added as long as one of them can make it smaller
        k=len(beq); E=np.eye(k); fix=np.vstack([np.hstack([Aeq[:,N:],E,-E,np.zeros((k,1))]),np.r_[np.zeros(n+2*k),1][None]]); F=np.vstack([Aeq[:,:N],-Au[:,:N]]); need=s.delta
        rng=np.random.default_rng(0); use=np.zeros(N,bool); use[rng.permutation(N)[:1500]]=True
        for it in range(200):
            c=np.where(use)[0]; A=np.hstack([F[:,c],fix]); f=np.r_[np.zeros(len(c)+n),np.ones(2*k+1)]; bd=[(0,1)]*len(c)+list(zip(lo,hi))+[(0,None)]*(2*k+1)
            q=linprog(f,-A[k:],[-need],A[:k],beq,bounds=bd,method='highs'); assert q.status==0,q.message
            y=np.clip(np.r_[q.eqlin.marginals,-q.ineqlin.marginals],-1,1); y[k]=max(0,y[k]); rc=-(y@F); re=-(y[:k]@Aeq[:,N:])
            low=y@np.r_[beq,need]+np.minimum(rc,0).sum()+np.minimum(re*lo,re*hi).sum()      # no choice of the unknowns has a smaller total error
            if low>1e-2 or q.fun<1e-7: break
            new=np.where((rc<-1e-9)&~use)[0]
            if not len(new): break
            use[new[np.argsort(rc[new])[:800]]]=True
        return low>1e-2,'total error at least %.3g'%low,N//2,it+1
def swaps(C):
    "permutations of the sites that preserve C: exchanges of two sites, and of two groups of equal sites"
    g=[]; cls=[]
    for i in range(18):
        for q in cls:
            p=list(range(18)); p[i],p[q[0]]=q[0],i
            if (C[np.ix_(p,p)]==C).all(): q.append(i); break
        else: cls.append([i])
    P=[]
    for q in cls:
        for a,b in zip(q,q[1:]): P.append([(a,b)])
    for q,r in itertools.combinations(cls,2):
        if len(q)==len(r): P.append(list(zip(q,r)))
    for (q,r),(u,v) in itertools.combinations([c for c in itertools.combinations(cls,2) if len(c[0])==len(c[1])],2):
        if not {*q,*r}&{*u,*v}: P.append(list(zip(q,r))+list(zip(u,v)))
    for z in P:
        p=list(range(18))
        for a,b in z: p[a],p[b]=b,a
        if (C[np.ix_(p,p)]==C).all(): g.append(p)
    return g
IDX={tuple(x):i for i,x in enumerate(ALL.tolist())}
def orbits(C,L):
    S={tuple(sorted(z)) for z in L}; g=swaps(C); seen=set(); reps=[]
    for z in sorted(S):
        if z in seen: continue
        reps.append(z); st=[z]; seen.add(z)
        while st:
            x=st.pop()
            for p in g:
                Y=ALL[list(x)][:,p]; Y=Y*Y[:,:1]; w=tuple(sorted(IDX[tuple(v)] for v in Y.tolist()))
                if w not in seen: seen.add(w); st.append(w)
    return reps
def one(a):
    "first linear program for all sets of a matrix; returns the orbits of the sets that remain, and the vectors that were found"
    i,row=a; t0=time.time(); C=matrix(row)[2]; sets=[]; indep.run(C,keep=sets); m=Mat(C); use=sets if len(sets)<=2000 else orbits(m.C,sets); L=[z for z in use if m.feasible(z) is not None]
    return i,row,(len(sets),len(use),len(L)),orbits(m.C,L),m.pool2,m.pool3,round(time.time()-t0)
def two(a):
    i,row,z,p2,p3=a; t0=time.time(); m=Mat(matrix(row)[2]); m.pool2,m.pool3=list(p2),list(p3); return i,z,m.full(z),round(time.time()-t0)
if __name__=="__main__":
    from multiprocessing import Pool
    rows=json.load(open(sys.argv[1]+'/structures_18.json')); L=json.load(open('open.json')) if sys.argv[2]=='all' else [int(i) for i in sys.argv[2].split(',')]; todo={}; ok={i:True for i in L}
    print('First program: matrix, (heavy sets, sets tested: one of every orbit if there are more than 2000, sets left), orbits of the sets left, seconds')
    with Pool(int(sys.argv[3])) as p:
        T=[]
        for i,row,n,R,p2,p3,sec in p.imap_unordered(one,[(i,rows[i]) for i in L]): print(i,n,len(R),sec,flush=True); T+=[(i,row,z,p2,p3) for z in R]
        print('Second program: matrix, set, (no solution, lower bound for the total error in the conditions, size, rounds), seconds')
        for i,z,r,sec in p.imap_unordered(two,T): ok[i]&=bool(r[0]); print(i,z,r,sec,flush=True)
    print(len(L),'matrices,',sum(ok.values()),'excluded; not excluded:',[i for i in L if not ok[i]])
