# usage: coarse.py n seconds d i : merge blocks into groups at random (only group sums kept), solve the small integer program
import sys,time,itertools,math,numpy as np
_a=sys.argv[:]; sys.argv=["x",_a[1]]; import lp_core as L; sys.argv=_a
from scipy.optimize import milp,linprog,LinearConstraint,Bounds
from scipy.sparse import csr_matrix,vstack,hstack,identity
n,e,M=L.n,L.e,L.M
def coarse(own,Q,groups,tl):
    # groups: list of site lists, partition of the sites, sites of one group arbitrary
    G=len(groups); S=np.zeros((G,n)); 
    for g,s in enumerate(groups): S[g,s]=1
    C=Q+(n/(n-1)*np.eye(n)-np.ones((n,n))/(n-1))/M; BQ=S@Q@S.T; BC=S@C@S.T; z=[len(s) for s in groups]
    X=L.cols(z); m=2*X-np.array(z); h=np.einsum('ij,jk,ik->i',m,np.linalg.pinv(BQ,rcond=1e-9),m); cap=np.minimum(1,1/np.maximum(h,1e-9)); N=len(X)
    size=np.array([math.prod(math.comb(int(a),int(b)) for a,b in zip(z,r)) for r in X.tolist()],float); size[(m==0).all(1)]/=2; size=np.minimum(size,28)
    iu=[(i,j) for i in range(G) for j in range(i,G)]; A=csr_matrix(np.array([m[:,i]*m[:,j] for i,j in iu]+[np.ones(N)],float))
    r0=n+10; qb=np.r_[[BQ[i,j] for i,j in iu],np.trace(Q)/n]; cb=np.r_[[BC[i,j] for i,j in iu],r0]; Zr=csr_matrix(A.shape)
    Aeq=vstack([hstack([A,Zr]),hstack([Zr,A])]).tocsr(); Aub=hstack([identity(N),-csr_matrix(np.diag(cap))]).tocsr(); b=np.r_[qb,cb]
    r=milp(np.zeros(2*N),constraints=[LinearConstraint(Aeq,b,b),LinearConstraint(Aub,-np.inf,0)],integrality=np.r_[np.zeros(N),np.ones(N)],bounds=Bounds(0,np.r_[size,size]),options=dict(time_limit=tl))
    return r.status,N
if __name__=="__main__":
    TL=float(_a[2]); a=list(map(int,_a[3:]))
    for d,i in zip(a[::2],a[1::2]):
        P,Z,R=L.dec(np.load(f"full_{n}_{d}.npy")[i]); own,Q=L.mats(P,Z,R); K=len(P); B=[[u for u in range(n) if own[u]==b] for b in range(K)]; rng=np.random.default_rng(0); t0=time.time(); st={}
        while time.time()-t0<TL:
            G=int(rng.integers(4,8)); lab=rng.integers(0,G,K); gr=[sum((B[b] for b in range(K) if lab[b]==g),[]) for g in range(G)]; gr=[g for g in gr if g]
            t=time.time(); s,N=coarse(own,Q,gr,10); u=st.setdefault((len(gr),s),[0,0,0.]); u[0]+=1;u[1]=max(u[1],N);u[2]+=time.time()-t
            if s==2: print("INFEASIBLE",[len(g) for g in gr],N,end=" "); break
        print(d,i,Z,"(groups,status):[count,maxN,time]",{k:[v[0],v[1],round(v[2],1)] for k,v in sorted(st.items())},round(time.time()-t0,1),flush=True)
