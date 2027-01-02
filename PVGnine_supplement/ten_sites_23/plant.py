# For a vertex law with support T (|T|=18) on 10 sites: all 5-sets P outside T whose images in R^45/span(A_T) have rank <= 4,
# and among them those with a positive dependency (then there is a law with support exactly T u P, 23 patterns).
import numpy as np,itertools,json,sys,time
from scipy.optimize import linprog
n=10; Pt=list(itertools.combinations(range(n),5)); Y=np.array([[int(i in y) for i in range(n)] for y in Pt])
A=np.array([Y[:,i]*Y[:,j] for i,j in itertools.combinations(range(n),2)]).astype(float)
def positive(u):
    m=u.shape[1]; c=np.r_[np.zeros(m),-1.0]
    Aeq=np.vstack([np.c_[u,np.zeros(len(u))],np.r_[np.ones(m),0]]); beq=np.r_[np.zeros(len(u)),1]
    Aub=np.c_[-np.eye(m),np.ones(m)]; r=linprog(c,A_ub=Aub,b_ub=np.zeros(m),A_eq=Aeq,b_eq=beq,bounds=[(0,None)]*m+[(None,None)],method='highs')
    return r.status==0 and -r.fun>1e-9
Ts=json.load(open(sys.argv[1])); which=int(sys.argv[2]); T=np.array(Ts[which]); out=np.setdiff1d(np.arange(252),T)
U,s,Vt=np.linalg.svd(A[:,T]); Q=U[:,len(T):]; u=Q.T@A[:,out]
R0=np.random.default_rng(7); sel=np.sort(R0.choice(len(out),40,replace=False)); u=u[:,sel]; out=out[sel]
pl=-(u[:,[3,11,20,33]]@np.array([1.,2.,.5,1.3])); u=np.c_[u,pl]; out=np.r_[out,999]   # planted positive 5-dependency
pl2=u[:,5]+u[:,6]-u[:,7]; u=np.c_[u,pl2]; out=np.r_[out,998]                          # planted rank-3 4-set, signs mixed
u/=np.linalg.norm(u,axis=0); m=u.shape[1]
t=time.time(); cand=set(); rank2=0
for i in range(m):
    for j in range(i+1,m):
        b1=u[:,i]; b2=u[:,j]-b1*(b1@u[:,j]); nb=np.linalg.norm(b2); b2/=nb
        R=u[:,j+1:]; R=R-np.outer(b1,b1@R)-np.outer(b2,b2@R)     # residual of all k>j
        nr=np.linalg.norm(R,axis=0)
        for a in range(R.shape[1]-2):
            k=j+1+a
            if nr[a]<1e-7:                                         # i,j,k of rank 2: every 5-set with them has rank <= 4
                rank2+=1
                for l,mm in itertools.combinations(range(k+1,m),2): cand.add((i,j,k,l,mm))
                continue
            r=R[:,a]/nr[a]; S=R[:,a+1:]; S=S-np.outer(r,r@S); ns=np.linalg.norm(S,axis=0)
            z=np.flatnonzero(ns<1e-7)
            for x,y in itertools.combinations(z,2): cand.add((i,j,k,k+1+x,k+1+y))
            for x in z:
                for y in range(a+1,R.shape[1]):
                    if y!=a+1+x: cand.add(tuple(sorted((i,j,k,k+1+x,j+1+y)))) if j+1+y>k else None
            ok=np.flatnonzero(ns>=1e-7); Sn=S[:,ok]/ns[ok]; G=Sn.T@Sn
            for x,y in zip(*np.nonzero(np.triu(np.abs(G)>1-1e-9,1))): cand.add((i,j,k,k+1+ok[x],k+1+ok[y]))
    if False: print('i',i,'candidates',len(cand),'rank-2 triples',rank2,round(time.time()-t),'s',flush=True)
pos=[c for c in cand if positive(u[:,list(c)])]
print('vertex',which,'rank<=4 five-sets',len(cand),'rank-2 triples',rank2,'with positive dependency',len(pos),round(time.time()-t),'s')
json.dump({'T':T.tolist(),'out':out.tolist(),'pos':[[int(out[x]) for x in c] for c in pos]},open('plant_%d.json'%which,'w'))
