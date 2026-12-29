# usage: blocks.py n delta timelimit
# r=n+10 classes: Q=(6-2e)I+eJ+cc^T+4S, S in {0,-1,1} inside the parts, {0,1} between; a=n/2+d, b=n/2-d
# for n=18,22 sites with S=1 in one part are twins, so S is given by blocks (part,size) and relations
import sys,itertools,time,json,numpy as np
n,d,TL=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]); t0=time.time()
a,b=n//2+d,n//2-d; e=4/(n-2); tar=(-(5+d)//2,-(5-d)//2); assert (5+d)%2==0
tar=(-((5+d)//2),-((5-d)//2)); print("n",n,"a,b",a,b,"row sums",tar,flush=True)
# state: parts tuple, sizes tuple, relations matrix (np int8)
def comp(P,Z,R):   # batch: P,Z (N,K), R (N,K,K) -> matrices with the same signature
    s=np.sqrt(Z.astype(float)); c=1-2*P; N,K=P.shape; X=4*R.astype(float); i=np.arange(K)
    X[:,i,i]=4*(Z-1)/Z                                   # (z-1)/z * z = z-1
    X=X+e+c[:,:,None]*c[:,None,:]; X=X*(s[:,:,None]*s[:,None,:]); X[:,i,i]+=6-2*e
    return X
def psd(P,Z,R):
    out=[]
    for k in range(0,len(P),50000): out.append(np.linalg.eigvalsh(comp(P[k:k+50000],Z[k:k+50000],R[k:k+50000]))[:,0]>-1e-7)
    return np.concatenate(out) if out else np.zeros(0,bool)
def canon(P,Z,R):
    K=len(P); col=[(P[i],Z[i]) for i in range(K)]
    m={x:i for i,x in enumerate(sorted(set(col)))}; col=[m[x] for x in col]
    def refine(col):
        while True:
            new=[(col[i],tuple(sorted((int(R[i][j]),col[j]) for j in range(K) if j!=i and R[i][j]))) for i in range(K)]
            m={x:i for i,x in enumerate(sorted(set(new)))}; new=[m[x] for x in new]
            if len(m)==len(set(col)): return new
            col=new
    best=None
    def rec(col):
        nonlocal best
        col=refine(col); cnt={}
        for x in col: cnt[x]=cnt.get(x,0)+1
        mul=[x for x in sorted(cnt) if cnt[x]>1]
        if not mul:
            o=sorted(range(K),key=lambda i:col[i]); key=(tuple(P[i] for i in o),tuple(Z[i] for i in o),tuple(int(R[o[i]][o[j]]) for i in range(K) for j in range(i)))
            if best is None or key<best: best=key
            return
        x=mul[0]; cl=[i for i in range(K) if col[i]==x]
        # twins inside a class: only one choice is needed
        seen=[]
        for i in cl:
            if any(all(R[i][k]==R[j][k] for k in range(K) if k!=i and k!=j) for j in seen): continue
            seen.append(i); c2=[2*y+1 for y in col]; c2[i]-=1; rec(c2)
    rec(col); return best
def unkey(k):
    P,Z,t=k; K=len(P); R=np.zeros((K,K),np.int8); it=iter(t)
    for i in range(K):
        for j in range(i): R[i,j]=R[j,i]=next(it)
    return P,Z,R
def grow(start,A,B,maxA):
    """all connected components containing start; returns complete ones. A,B: room"""
    done=set(); level={canon(*x) for x in start}; tot=0
    while level:
        nxt=set(); tot+=len(level); print("  blocks",len(next(iter(level))[0]),"states",len(level),"complete",len(done),round(time.time()-t0,1),flush=True)
        for key in level:
            if time.time()-t0>TL: print("TIMEOUT"); return None
            P,Z,R=unkey(key); K=len(P); P_=np.array(P);Z_=np.array(Z)
            row=R.astype(int)@Z_+Z_-1; df=[i for i in range(K) if row[i]!=tar[P[i]]]
            ra=A-sum(z for p,z in zip(P,Z) if p==0); rb=B-sum(z for p,z in zip(P,Z) if p==1)
            if not df: done.add(key)
            # room test: a row can go down only by blocks of its part, up only by the other part
            bad=False
            for i in df:
                g=tar[P[i]]-row[i]; rs,ro=(ra,rb) if P[i]==0 else (rb,ra)
                if g<0 and -g>rs or g>0 and g>ro: bad=True
            if bad: continue
            NP=[];NZ=[];NR=[]
            for p,room in ((0,ra),(1,rb)):
                if room<=0: continue
                V=np.array(list(itertools.product(*[((0,-1) if P[i]==p else (0,1)) for i in range(K)])),np.int8)
                V=V[V[:,df[0]]!=0] if df else V[V.any(1)]
                if not len(V): continue
                mz=min(room,max(z for q,z in zip(P,Z) if q==0)) if (p==0 and maxA) else room
                for z in range(1,mz+1):
                    N=len(V); R2=np.zeros((N,K+1,K+1),np.int8); R2[:,:K,:K]=R; R2[:,K,:K]=V; R2[:,:K,K]=V
                    NP.append(np.tile(np.append(P_,p),(N,1))); NZ.append(np.tile(np.append(Z_,z),(N,1))); NR.append(R2)
            if not NP: continue
            NP=np.concatenate(NP);NZ=np.concatenate(NZ);NR=np.concatenate(NR); ok=psd(NP,NZ,NR)
            for i in np.flatnonzero(ok): nxt.add(canon(tuple(NP[i].tolist()),tuple(NZ[i].tolist()),NR[i]))
        level=nxt
    return done
main=grow([((0,),(z,),np.zeros((1,1),np.int8)) for z in range(1,a+1)],a,b,True)
if main is None: sys.exit()
main=[k for k in main if sum(z for p,z in zip(k[0],k[1]) if p==0)==a]; print("components with all of A:",len(main))
rem=max([b-sum(k[1])+a for k in main],default=0)
Bc=[]
if rem>0:
    x=grow([((1,),(z,),np.zeros((1,1),np.int8)) for z in range(1,rem+1)],0,rem,False)
    if x is None: sys.exit()
    Bc=sorted(x,key=lambda k:(sum(k[1]),k))
print("components inside B:",len(Bc),[k[1] for k in Bc][:12])
def join(x,y):
    P,Z,R=unkey(x);P2,Z2,R2=unkey(y);K=len(P);L=len(P2);R3=np.zeros((K+L,K+L),np.int8);R3[:K,:K]=R;R3[K:,K:]=R2; return canon(P+P2,Z+Z2,R3)
res=set()
def rec(x,i,left):
    if left==0: res.add(x); return
    for j in range(i,len(Bc)):
        s=sum(Bc[j][1])
        if s<=left:
            y=join(x,Bc[j]); P,Z,R=unkey(y)
            if psd(np.array([P]),np.array([Z]),R[None])[0]: rec(y,j,left-s)
for k in main: rec(k,0,a+b-sum(k[1]))
print("STRUCTURES",n,d,len(res),round(time.time()-t0,1),"s"); json.dump(sorted(res),open(f"st_{n}_{d}.json","w"))
