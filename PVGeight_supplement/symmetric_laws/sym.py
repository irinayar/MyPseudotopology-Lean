# laws on n sites invariant under a small group acting on the sites (optionally combined with x -> -x).
# usage: sym.py n target seconds_total workers
import sys,time,itertools,random,json
import numpy as np
from collections import Counter
KL=int(sys.argv[7]) if len(sys.argv)>7 else 0
KM=int(sys.argv[5]) if len(sys.argv)>5 else 9000
def closure(gens):
    e=tuple(range(len(gens[0]))); G={e}; fr=[e]
    while fr:
        nx=[]
        for a in fr:
            for g in gens:
                b=tuple(g[i] for i in a)
                if b not in G: G.add(b); nx.append(b)
        fr=nx
    return sorted(G)
def cyc(n,*cs):
    p=list(range(n))
    for c in cs:
        for i in range(len(c)): p[c[i]]=c[(i+1)%len(c)]
    return tuple(p)
def groups():
    L=[]
    for m in range(3,22): L.append((f"C{m}",[cyc(m,range(m))]))
    for m in range(3,12): L.append((f"D{m}",[cyc(m,range(m)),tuple((-i)%m for i in range(m))]))
    aff=lambda p,a:[tuple((i+1)%p for i in range(p)),tuple(a*i%p for i in range(p))]
    L+=[("7:3",aff(7,2)),("7:6",aff(7,3)),("5:4",aff(5,2)),("13:3",aff(13,3)),("11:5",aff(11,3)),("13:4",aff(13,5)),("17:4",aff(17,4)),("17:8",aff(17,2)),("19:3",aff(19,7)),("9:3",aff(9,4)),("9:6",aff(9,2)),("8:2a",aff(8,3)),("8:2b",aff(8,5))]
    L+=[("A4",[cyc(4,(0,1,2)),cyc(4,(1,2,3))]),("S4",[cyc(4,(0,1,2,3)),cyc(4,(0,1))]),("A5",[cyc(5,(0,1,2,3,4)),cyc(5,(0,1,2))]),
        ("C3xC3",[cyc(6,(0,1,2)),cyc(6,(3,4,5))]),("C3xS3",[cyc(6,(0,1,2)),cyc(6,(3,4,5)),cyc(6,(3,4))]),("3^2:2",[cyc(6,(0,1,2)),cyc(6,(3,4,5)),cyc(6,(0,1),(3,4))]),
        ("3^2:4",[cyc(6,(0,1,2)),cyc(6,(3,4,5)),cyc(6,(0,3,1,4),(2,5))]),("C2xC4",[cyc(6,(0,1)),cyc(6,(2,3,4,5))]),("C4xC4",[cyc(8,(0,1,2,3)),cyc(8,(4,5,6,7))]),("C2^3",[cyc(6,(0,1)),cyc(6,(2,3)),cyc(6,(4,5))]),
        ("Q8",[cyc(8,(0,1,2,3),(4,5,6,7)),cyc(8,(0,4,2,6),(1,7,3,5))]),("C2xA4",[cyc(6,(0,1,2)),cyc(6,(1,2,3)),cyc(6,(4,5))]),("C5xC5",[cyc(10,range(5)),cyc(10,range(5,10))]),("2^3:7",None)]
    # AGL(1,8) = 2^3:7
    mul=lambda a:(a<<1)^(0b1011 if a&4 else 0)
    L[-1]=("2^3:7",[tuple(i^1 for i in range(8)),tuple(mul(i)&7 for i in range(8))])
    return L
def actions(gens,n):
    G=closure(gens); ix={g:i for i,g in enumerate(G)}; N=len(G); mu=lambda a,b:tuple(a[i] for i in b)   # (a*b)(i)=a(b(i))
    subs={}
    for a in G:
        for b in G:
            H=frozenset(closure([a,b]))
            if N//len(H)<=n and H not in subs: subs[H]=1
        if N>40 and len(subs)>400: break
    inv=lambda a:tuple(sorted(range(len(a)),key=a.__getitem__))
    reps=[]; seen=set()
    for H in sorted(subs,key=lambda H:(len(H),sorted(H))):
        if H in seen: continue
        for g in G: seen.add(frozenset(mu(mu(g,h),inv(g)) for h in H))
        reps.append(H)
    acts=[]
    for H in reps:
        cos=[]; where={}
        for g in G:
            if g in where: continue
            c=[mu(g,h) for h in H]
            for x in c: where[x]=len(cos)
            cos.append(g)
        acts.append([tuple(where[mu(g,c)] for c in cos) for g in G])
    # characters G -> +-1
    sg=[]
    k=len(gens)
    for s in itertools.product((1,-1),repeat=k):
        val={tuple(range(len(gens[0]))):1}; fr=list(val); ok=True
        while fr and ok:
            nx=[]
            for a in fr:
                for g,t in zip(gens,s):
                    b=mu(a,g); v=val[a]*t
                    if b in val: ok&=val[b]==v
                    else: val[b]=v; nx.append(b)
            fr=nx
        if ok: sg.append([val[g] for g in G])
    return G,acts,sg
def multisets(deg,n,i=0):
    if n==0: yield []; return
    if i==len(deg): return
    for k in range(n//deg[i],-1,-1):
        for r in multisets(deg,n-k*deg[i],i+1): yield [i]*k+r
def jobs(n,rng):
    J=[]
    for name,gens in groups():
        G,acts,sg=actions(gens,n); deg=[len(a[0]) for a in acts]
        ms=list(itertools.islice(multisets(deg,n),4000)); ms=[m for m in ms if m.count(next((i for i,d in enumerate(deg) if d==1),-1))<=n//2]
        rng.shuffle(ms); out=[]
        for m in ms:
            P=[]
            for j in range(len(G)):
                p=[]; 
                for i in m: o=len(p); p+= [o+x for x in acts[i][j]]
                P.append(tuple(p))
            if len(set(P))<len(G): continue
            for s in sg: out.append((name,m,[deg[i] for i in m],P,s))
            if len(out)>=60: break
        J+=out[:60]
    rng.shuffle(J); J.sort(key=lambda j:-len(j[3])); return J
def init(n_):
    global n,X,W,LUT
    n=n_; import scipy.optimize; X=np.array([sum(1<<i for i in c) for c in itertools.combinations(range(n),n//2)],dtype=np.int64)
def run(job):
    import scipy.sparse as sp
    from scipy.optimize import milp,LinearConstraint,Bounds,linprog
    name,m,deg,P,s,target,tl=job; full=(1<<n)-1; t0=time.time()
    best=None; ims=[]
    for p,e in zip(P,s):
        y=np.zeros_like(X)
        for i in range(n): y|=((X>>i)&1)<<p[i]
        if e<0: y^=full
        ims.append(y)
    ims=np.array(ims); mn=ims.min(0); keep=np.where(mn==X)[0]
    ims=np.sort(ims[:,keep],axis=0); size=1+(np.diff(ims,axis=0)!=0).sum(0)
    ok=size<=target; ims=ims[:,ok]; size=size[ok]; K=len(size)
    if K==0 or K>KM or K<=KL: return (name,deg,min(s),K,"skip",None,None)
    pr=[(i,j) for i in range(n) for j in range(i)]
    B=np.zeros((len(pr)+n,K)); c=np.array([[1.0 if (g>>i)&1 else -1.0 for i in range(1)] for g in [0]])
    V=((ims[None,:,:]>>np.arange(n)[:,None,None])&1)*2-1   # n,|G|,K
    for r,(i,j) in enumerate(pr): B[r]=(V[i]*V[j]).mean(0)+1/(n-1)
    for i in range(n): B[len(pr)+i]=V[i].mean(0)
    B=np.unique(np.round(B,9),axis=0); B=B[np.abs(B).max(1)>1e-7]
    cap=(n/((n-1)*(n+4)) if n%4==0 else 2*(n-2)/((n-1)*(n+2)))     # mass of one pattern; class bound for n=2 mod 4
    if n%4==2: cap=(n-2)/((n-1)*(n+2))
    ip=(V*V[:,:1,:]).sum(0).astype(float)      # product of the first pattern of the orbit with every image (each pattern equally often)
    w=ip*(ip+4)/(n*(n+4)) if n%4==0 else (ip*ip-4)/(n*n-4)
    cap=cap/(w.mean(0)*size)                      # mass of one pattern of the orbit
    A=B*size*cap; one=size*cap
    lp=linprog(size,A_eq=np.vstack([A,one]),b_eq=np.r_[np.zeros(len(A)),1],bounds=(0,1),method="highs")
    if lp.status==2: return (name,deg,min(s),K,"LPinf",None,None)
    I=np.eye(K); r=len(A)
    Aeq=sp.hstack([sp.csr_matrix(np.vstack([A,one])),sp.csr_matrix((r+1,K))]); Aub=sp.hstack([sp.identity(K),-sp.identity(K)])
    q=milp(np.r_[np.zeros(K),size],constraints=[LinearConstraint(Aeq,np.r_[np.zeros(r),1],np.r_[np.zeros(r),1]),LinearConstraint(Aub,-np.inf,0),LinearConstraint(np.r_[np.zeros(K),size][None,:],0,target)],integrality=np.r_[np.zeros(K),np.ones(K)],bounds=Bounds(0,1),options={"time_limit":tl})
    if q.x is not None:
        z=[k for k in range(K) if q.x[k]>1e-7]; return (name,deg,min(s),K,"FOUND",int(size[z].sum()),[(sorted(set(int(v) for v in ims[:,k])),float(q.x[k]*cap[k])) for k in z])
    return (name,deg,min(s),K,"none" if q.status==2 else "time",None,None)
if __name__=="__main__":
    from multiprocessing import Pool
    n_,target,tot,w=map(int,sys.argv[1:5]); rng=random.Random(1); t0=time.time(); J=jobs(n_,rng); print("jobs",len(J),round(time.time()-t0,1),flush=True)
    C=Counter(); found=[]; bestv=target+1
    with Pool(w,initializer=init,initargs=(n_,)) as pool, open(f"sym{n_}.txt","w") as f:
        for r in pool.imap_unordered(run,[j+(target,float(sys.argv[6]) if len(sys.argv)>6 else 15) for j in J]):
            C[r[4]]+=1; f.write(json.dumps(r[:6])+"\n")
            if r[4]=="FOUND":
                found.append(r); json.dump(found,open(f"found{n_}.json","w"))
                if r[5]<bestv: bestv=r[5]; print("FOUND",r[:6],round(time.time()-t0),flush=True)
            if time.time()-t0>tot: print("stopped at time limit"); pool.terminate(); break
    print(n_,dict(C),"best",bestv,round(time.time()-t0),flush=True)
