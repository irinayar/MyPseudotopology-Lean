"""Find, for every block matrix listed by tenmore.py, a pair of test functions U, U' that excludes it.
usage: python tenmore_tests.py n blocks.json certificates.json     (floating point; tenmore_check.py checks the result)

Blocks of size 1 in the same part with the same neighbours are put into one group; the test functions depend only on the
sums s_a of x over the groups. Inside a group Q is lam times the identity on vectors with sum 0: lam = 2-2e for a block
and lam = 6-2e for a group of single sites, e = 4/(n-2)."""
import sys,json,os,time
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np
from scipy.optimize import linprog
SC=1000000
def groups(st):
    d,bl,ad=st; g={}
    for a,(b,nb) in enumerate(zip(bl,ad)): g.setdefault((b[0],tuple(nb)) if b[1]==1 else a,[]).append(a)
    return sorted(g.values())
def data(n,st):
    d,bl,ad=st; g=groups(st); e=4/(n-2); k=np.array([b[1] for b in bl]); c=np.array([1 if b[0]==1 else -1 for b in bl]); G=np.array(ad)
    cc=np.outer(c,c); T=cc+4*np.where(cc>0,-G,G); K=np.outer(k,k)
    Q=(T+e)*K+np.diag(4*k**2+(2-2*e)*k); C=(T-1)*K+np.diag(4*k**2+(n+6)*k)
    Z=np.array([[a in x for a in range(len(k))] for x in g],float); lam=np.array([6-2*e if len(x)>1 else 2-2*e for x in g])
    return (Z@k).astype(int),lam,Z@Q@Z.T,Z@C@Z.T,e
def vectors(k):
    U=np.zeros((1,0),np.int16); rest=int(sum(k))
    for a in k:
        rest-=a; v=np.arange(-a,a+1,2,dtype=np.int16); U=np.hstack([np.repeat(U,len(v),0),np.tile(v,len(U))[:,None]]); U=U[abs(U.sum(1))<=rest]
    f=U[np.arange(len(U)),(U!=0).argmax(1)]; return U[f>=0]
def solve(F,h,bC,bQ):
    sc=1/np.maximum(abs(bC)+abs(bQ),1); q=np.minimum(1,1/h); r=len(bC)
    A=np.vstack([np.hstack([F.T,F.T]),np.hstack([0*F.T,(F*q[:,None]).T])])*np.r_[sc,sc][:,None]
    s=linprog(np.r_[np.zeros(2*len(F)),np.ones(4*r)],A_eq=np.hstack([A,np.eye(2*r),-np.eye(2*r)]),b_eq=np.r_[bC*sc,bQ*sc],method='highs')
    y=-s.eqlin.marginals*np.r_[sc,sc]; return s.fun,y[:r],y[r:]
def parts(U,sz=200000):
    for i in range(0,len(U),sz): yield U[i:i+sz].astype(float)
def find(n,st,full=False):
    k,lam,Q,C,e=data(n,st); m=len(k); U=vectors(k); D=1/np.sqrt(k); w,E=np.linalg.eigh(D[:,None]*Q*D); nz=w>1e-9
    H=np.diag(-1/(k*lam))+(D[:,None]*E[:,nz]/w[nz])@(D[:,None]*E[:,nz]).T; h0=(k/lam).sum()
    if not full:
        g=[]
        for i in range(m):
            if nz[i]:
                if g and abs(w[i]-w[g[-1][0]])<1e-7: g[-1].append(i)
                else: g.append([i])
        ls=sorted(set(lam)); R=[]; 
        for u in parts(U):
            W=(u*D)@E; F=np.stack([(k[lam==l]-u[:,lam==l]**2/k[lam==l]).sum(1) for l in ls]+[(W[:,x]**2).sum(1) for x in g]+[h0+((u@H)*u).sum(1)],1)
            R.append(np.unique(np.round(F,5),axis=0))
        R=np.unique(np.vstack(R),axis=0); mul=np.array([(k[lam==l]-1).sum() for l in ls]+[len(x) for x in g]); l=np.array(ls+[w[x[0]] for x in g])
        fun,a,b=solve(R[:,:-1],R[:,-1],(l+n+4+2*e)*mul,l*mul)
        def mat(z):
            M=np.diag(-sum(zi*(lam==li) for zi,li in zip(z,ls))/k).astype(float)
            for zi,x in zip(z[len(ls):],g): V=D[:,None]*E[:,x]; M+=zi*V@V.T
            return M
    else:
        iu=np.triu_indices(m); u=U.astype(float); F=np.hstack([np.ones((len(U),1)),u[:,iu[0]]*u[:,iu[1]]])
        fun,a,b=solve(F,h0+((u@H)*u).sum(1),np.r_[n+10,C[iu]],np.r_[7-e,Q[iu]])
        def mat(z): M=np.zeros((m,m)); M[iu]=z[1:]; return (M+M.T)/2
    YC,YQ=mat(a),mat(b)
    if fun<1e-4: return fun,0.0,len(U),None
    s=SC/max(abs(YC).max(),abs(YQ).max()); YC=np.rint(YC*s); YQ=np.rint(YQ*s)
    u1=-int(min(((u@YC)*u).sum(1).min() for u in parts(U))); bits=32
    while bits>16 and (abs(H).sum()+m*m)*2.0**bits*max(k)**2>2.0**61: bits-=1
    lo=float('inf')
    for u in parts(U):
        f=((u@YC)*u).sum(1)+u1; lo=min(lo,float((((u@YQ)*u).sum(1)+(h0+((u@H)*u).sum(1))*f-2*n*n*f/2**bits).min()))
    u0=int(np.ceil(-lo+1)); tot=(7-e)*u0+(YQ*Q).sum()+(n+10)*u1+(YC*C).sum()
    return fun,tot,len(U),dict(u0=u0,Y=YQ.astype(int).tolist(),u1=u1,Y1=YC.astype(int).tolist(),bits=bits)
if __name__=='__main__':
    n=int(sys.argv[1]); A=json.load(open(sys.argv[2])); out=[]; t0=time.time(); bad=0; lim=int(sys.argv[4]) if len(sys.argv)>4 else 20000
    for i,st in enumerate(A):
        fun,tot,N,ct=find(n,st); kind='eigenspaces'
        if tot>=-1 and N<lim: fun,tot,N,ct=find(n,st,True); kind='all products'
        if tot>=-1: bad+=1; ct=None
        out.append(ct); print(i,'parts',n//2+st[0],n//2-st[0],'vectors',N,kind,'gap',round(float(fun),4),'sum',round(float(tot),1),round(time.time()-t0,1),'s',flush=True)
    with open(sys.argv[3],'w') as f: f.write('[\n'+',\n'.join(json.dumps(x,separators=(',',':')) for x in out)+'\n]\n')
    print('excluded',len(A)-bad,'of',len(A))
