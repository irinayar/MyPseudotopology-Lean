"""Search for the twelve patterns of a further pair of sites l,m with C_lm=-5, with exact integers.
Given: patterns X with doubled weights V2 (unit 1/340, 10 or 15), among them the twelve patterns with equal values at the sites 0,1.
The missing patterns z have z_0!=z_1 and z_l=z_m.  They are chosen one after the other.  The twelve patterns of l,m have the doubled weights
10 (four times) and 15 (eight times), six patterns for each value at l, and those with the value 1 have the doubled weight 80.
R = 340 Cov - sum of v x x^T over the chosen patterns must be positive semidefinite.  A pattern z of weight w is excluded if an integer
vector y has y^T R y < w (y.z)^2.  Floating-point numbers only propose y."""
import numpy as np,itertools
_b=(((np.arange(65536)[:,None]>>np.arange(16))&1)*2-1).astype(np.int64); _b=_b[_b.sum(1)==0]
ZALL=np.vstack([np.hstack([np.full((len(_b),1),e),np.full((len(_b),1),-e),_b]) for e in (1,-1)])      # z_0=-z_1, balanced: 25740
BASE=360*np.eye(18,dtype=np.int64)-20*np.ones((18,18),dtype=np.int64)
SC=1<<12
def proof(R,Rp,z,w):
    """True if the integers show that R-w z z^T is not positive semidefinite, for every row of z"""
    y=np.rint(SC*(z@Rp)/np.maximum(1e-300,np.abs(z@Rp).max(1))[:,None]).astype(np.int64)          # |y|<=4096
    return np.einsum('ab,bc,ac->a',y,R,y)<w*(y*z).sum(1)**2                                       # < 4096^2*18^2*400 < 2^42
def start(X,V2):
    """R after the given patterns and the patterns z in the range of R (exact)"""
    R=BASE-(X.T*V2)@X; e,U=np.linalg.eigh(R.astype(float)); Rp=np.linalg.pinv(R.astype(float),rcond=1e-9,hermitian=True); N=U[:,np.abs(e)<1e-6]
    # integer kernel vectors: rational reconstruction from the reduced echelon form
    import sympy as sp
    K=sp.Matrix(R).nullspace(); K=np.array([[int(t*sp.ilcm(*[q.q for q in k])) for t in k] for k in K],dtype=np.int64); assert (R@K.T==0).all()
    Z=ZALL[(ZALL@K.T==0).all(1)]         # y=k: y^T R y=0<w(y.z)^2 for the others
    return R,Rp,Z
def search(X,V2,R0,Rp0,Z,l,m):
    X=X.astype(np.int64); known=X[:,l]==X[:,m]; nl=4-int((known&(V2==10)).sum()); nh=8-int((known&(V2==15)).sum()); g=[6-int((known&(X[:,l]==s)).sum()) for s in (1,-1)]
    pl=80-int(V2[known&(X[:,l]==1)].sum())
    if nl<0 or nh<0 or min(g)<0 or pl<0: return 0,[]
    oth=[k for k in range(18) if k not in(l,m)]; df=(X[:,oth]!=X[:,[l]])&known[:,None]; ch=df[V2==15].sum(0); cl=df[V2==10].sum(0)
    # at each other site the patterns of the pair with a different value are six of weight 15, or three of weight 10 and four of weight 15
    bad=lambda h,l_:(h>6)|(l_>3)|((h>4)&(l_>0))
    if bad(ch,cl).any(): return 0,[]
    Y=Z[Z[:,l]==Z[:,m]]; A=np.vstack([Y]*(int(nl>0)+int(nh>0))) if nl+nh else Y[:0]; w=np.concatenate(([np.full(len(Y),10)] if nl else [])+([np.full(len(Y),15)] if nh else [])+[np.zeros(0,int)]).astype(np.int64)
    d=(A[:,oth]!=A[:,[l]]).astype(np.int64); XX=((X@X.T)**2-4)//32; sx=160-XX@V2; P=A@X.T; W=(P*P-4)//32; U=(P+2)//4
    ok=((5+U)*(V2+w[:,None])<=180).all(1)&((W@V2)+10*w<=160)&((W*w[:,None])<=sx).all(1); hv=w==15
    ok&=~bad(ch+d*hv[:,None],cl+d*~hv[:,None]).any(1); ok&=np.where(A[:,l]==1,g[0]>0,g[1]>0); A,w,d,W=A[ok],w[ok],d[ok],W[ok]
    if len(A):
        lev=w*np.einsum('ab,bc,ac->a',A,Rp0,A); t=np.nonzero(lev>1+1e-6)[0]; pr=proof(R0,Rp0,A[t],w[t]); k=np.ones(len(A),bool); k[t[pr]]=False; A,w,d,W=A[k],w[k],d[k],W[k]
    hv=w==15; G=A@A.T; WW=(G*G-4)//32; u=(G+2)//4; s0=160-10*w-W@V2
    comp=((5+u)*(w[:,None]+w)<=180)&(np.abs(G)<18)&(WW*w<=s0[:,None])&(WW*w[:,None]<=s0)
    sols=[]; cnt=[0]
    def rec(ch,cl,nl,nh,g,c,R,Rp,s,sel):
        cnt[0]+=1
        if nl==0 and nh==0:
            if (((ch==6)&(cl==0))|((ch==4)&(cl==3))).all(): sols.append(tuple(sel))
            return
        if (~(((ch<=6)&(6-ch<=nh)&(cl==0))|((ch<=4)&(4-ch<=nh)&(cl<=3)&(3-cl<=nl)))).any(): return
        # a list of candidates of which at least one must be chosen
        h=hv[c]; L=[c[h]] if nh else [];  L+=[c[~h]] if nl else []
        for q in range(16):
            D=d[c,q]==1
            if ch[q]<4 or 4<ch[q]<6: L.append(c[D&h])
            elif 0<cl[q]<3: L.append(c[D&~h])
        B=min(L,key=len); dead=np.zeros(len(A),bool)
        for a in B:
            dead[a]=True; H=bool(hv[a]); ch2=ch+d[a]*H; cl2=cl+d[a]*(not H); nh2=nh-H; nl2=nl-(not H)
            if bad(ch2,cl2).any(): continue
            g2=list(g); g2[0 if A[a,l]==1 else 1]-=1; s2=s-WW[a]*w[a]; k=c[~dead[c]&comp[a,c]]; k=k[(s2[k]>=0)&(hv[k] if nl2==0 else True)&(~hv[k] if nh2==0 else True)]
            if g2[0]==0: k=k[A[k,l]==-1]
            if g2[1]==0: k=k[A[k,l]==1]
            hk=hv[k][:,None]; k=k[~bad(ch2+d[k]*hk,cl2+d[k]*~hk).any(1)]
            R2=R-w[a]*np.outer(A[a],A[a]); p=Rp@A[a]; den=1/w[a]-A[a]@p
            if len(k)<nl2+nh2: cnt[0]+=1; continue
            Rp2=Rp+np.outer(p,p)/den if den>1e-7 else np.linalg.pinv(R2.astype(float),rcond=1e-9,hermitian=True)
            z=A[k]; ex=np.zeros(len(k),bool)
            if den<=1e-7:      # new kernel vector p
                t=np.nonzero(np.abs(z@p)>1e-7)[0]
                if len(t):
                    y=np.rint(p/np.abs(p)[np.abs(p)>1e-9].min()*840).astype(np.int64); good=(R2@y==0).all()
                    if not good: y=np.rint(SC*p/np.abs(p).max()).astype(np.int64)
                    ex[t]=(y@R2@y<w[k[t]]*(z[t]@y)**2)
            t=np.nonzero(~ex&(w[k]*np.einsum('ab,bc,ac->a',z,Rp2,z)>1+1e-6))[0]
            if len(t): ex[t]=proof(R2,Rp2,z[t],w[k[t]])
            k=k[~ex]
            if len(k)>=nl2+nh2: rec(ch2,cl2,nl2,nh2,g2,k,R2,Rp2,s2-0,sel+[int(a)])
            else: cnt[0]+=1
    rec(ch,cl,nl,nh,g,np.arange(len(A)),R0,Rp0,s0,[])
    return cnt[0],[(A[list(q)],w[list(q)]) for q in sols if sum(int(w[t]) for t in q if A[t,l]==1)==pl]

def one(z):
    import classes12 as cs
    k,(i,c,v)=z; X=cs.pat(cs.A[i],c); v=np.array(v); R,Rp,Z=start(X,v); return k,[(l,m)+search(X,v,R,Rp,Z,l,m) for l in range(18) for m in range(l) if (l,m)!=(1,0)]
if __name__=='__main__':        # every set of twelve patterns and every pair l,m
    import sys,time,json,pickle; from multiprocessing import Pool; t0=time.time(); J=list(enumerate(json.load(open('sets12.json')))); al=[]
    with Pool(int(sys.argv[1])) as p:
        for x in p.imap_unordered(one,J):
            al.append(x)
            if len(al)%40==0: print(len(al),'%.0f s'%(time.time()-t0),flush=True)
    al.sort(); F=[y for a in al for y in a[1]]; print('sets',len(al),'tests',len(F),'nodes',sum(y[2] for y in F),'completions',sum(len(y[3]) for y in F)); pickle.dump(al,open('second.pkl','wb'))
