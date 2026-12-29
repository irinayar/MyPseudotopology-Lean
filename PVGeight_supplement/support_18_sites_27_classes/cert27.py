import pickle,itertools,sys,time, numpy as np
from scipy.optimize import linprog
from collections import defaultdict
L=pickle.load(open("u27.pkl","rb")); idx=int(sys.argv[1]); a,b,E,name=L[idx]; n=18
col=[0]*a+[1]*b
import networkx as nx
G=nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(E)
# generators of the coloured automorphism group: automorphisms of components + swaps of isomorphic components
comps=[sorted(c) for c in nx.connected_components(G)]; gens=[]
nm=lambda u,v:u["c"]==v["c"]
for v in G: G.nodes[v]["c"]=col[v]
for i,c in enumerate(comps):
    H=G.subgraph(c)
    for f in itertools.islice(nx.isomorphism.GraphMatcher(H,H,node_match=nm).isomorphisms_iter(),200):
        if any(f[v]!=v for v in f): gens.append(f)
    for d in comps[i+1:]:
        f=next(nx.isomorphism.GraphMatcher(H,G.subgraph(d),node_match=nm).isomorphisms_iter(),None)
        if f: h=dict(f); h.update({w:v for v,w in f.items()}); gens.append(h); break
if a==b:   # swap of the two parts
    H=nx.Graph(G); 
    for v in H: H.nodes[v]["c"]=1-col[v]
    f=next(nx.isomorphism.GraphMatcher(G,H,node_match=nm).isomorphisms_iter(),None)
    if f: gens.append(f)
gp=[np.array([g.get(v,v) for v in range(n)]) for g in gens]
C=[c for c in itertools.combinations(range(n),n//2) if 0 in c]; X=-np.ones((len(C),n),int)
for i,c in enumerate(C): X[i,list(c)]=1
key=lambda Y:((Y*Y[:,:1]>0)@(1<<np.arange(n)))
K=key(X); order=np.argsort(K); Ks=K[order]
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components as cc
rows=[];cols=[]
for g in gp:
    j=order[np.searchsorted(Ks,key(X[:,g]))]; rows.append(np.arange(len(X))); cols.append(j)
R=np.concatenate(rows);J=np.concatenate(cols); no,lab=cc(sp.coo_matrix((np.ones(len(R)),(R,J)),shape=(len(X),)*2),directed=False)
size=np.bincount(lab); rep=np.zeros(no,int); rep[lab[::-1]]=np.arange(len(X))[::-1]
A=np.zeros((n,n))
for i,j in E: A[i,j]=A[j,i]=1
s=np.array(col); same=np.equal.outer(s,s)
CX=28*np.eye(n)+np.where(same,-1,-3)+4*A; Q=5.5*np.eye(n)+np.where(same,.25,-1.75)+4*A
# pair orbits
pid={p:i for i,p in enumerate(itertools.combinations(range(n),2))}; par=list(range(len(pid)))
def find(x):
    while par[x]!=x: par[x]=par[par[x]]; x=par[x]
    return x
for g in gp:
    for (i,j),k in pid.items(): par[find(pid[tuple(sorted((g[i],g[j])))])]=find(k)
orb=defaultdict(list)
for p,k in pid.items(): orb[find(k)].append(p)
Xr=X[rep]; O=list(orb.values())
Ar=np.array([[0]*no for _ in O],float); rn=[];rq=[]
for u,o in enumerate(O):
    I=[p[0] for p in o];J=[p[1] for p in o]; Ar[u]=(Xr[:,I]*Xr[:,J]).sum(1); rn.append(sum(CX[p] for p in o)); rq.append(sum(Q[p] for p in o))
w,V=np.linalg.eigh(Q); W=(Xr@V)**2; pos=w>1e-7
qm=1/(W[:,pos]/w[pos]).sum(1); qm[(W[:,(~pos)]>1e-7).any(1)&True]=0 if False else qm[(W[:,(~pos)]>1e-7).any(1)]
null=np.array([ (abs(Xr@V[:,k])>1e-7) & (abs(V[:,k].sum())<1e-6) for k in range(n) if not pos[k]]).any(0) if (~pos).sum() else np.zeros(no,bool)
qm[null]=0

qm=np.minimum(qm,1)*(1+1e-7)
m=((np.einsum('ij,jk,ik->i',Xr,A,Xr)+12)/8).round().astype(int); c=1-2*s; d=Xr@c; wc=(d*d-4)//32
tri=all(len(co)==3 for co in comps); hv=(m==6)&tri; ic=int(np.where(wc==10)[0][0]); hv[ic]=False
srt=sorted([int(wc[i]) for i in np.where(hv)[0] for _ in range(size[i])],reverse=True)
import json
Z=np.zeros_like(Ar); ne=len(O)
def cert(used,k):
    A1=[np.hstack([Ar,Z]),np.hstack([Z,Ar]),np.r_[np.ones(no),np.zeros(no)][None],np.r_[np.zeros(no),np.ones(no)][None]]; b1=np.r_[rn,rq,27,5.75]
    if k is not None: A1.append(np.r_[hv*1.,np.zeros(no)][None]); b1=np.r_[b1,k]
    A1=np.vstack(A1); 
    G=[-np.hstack([-A1,np.ones((len(A1),1))])*1.0]  # placeholder
    up=np.hstack([A1,-np.ones((len(A1),1))]); dn=np.hstack([-A1,-np.ones((len(A1),1))])
    rows=[up,dn]; rh=[b1,-b1]
    if k is not None:
        W=sum(srt[:k]); h=np.zeros(2*no+1); h[no:2*no]=(9.+k)*hv; h[no+ic]=W; h[-1]=-1; rows.append(h[None]); rh.append([7.*k+W])
    D=np.hstack([-np.diag(qm),np.eye(no),np.zeros((no,1))]); rows.append(D); rh.append(np.zeros(no))
    l=np.zeros(2*no+1); u=np.r_[size.astype(float),np.full(no,30.),1e4]; l[ic]=u[ic]=used
    z=linprog(np.r_[np.zeros(2*no),1],A_ub=np.vstack(rows),b_ub=np.concatenate(rh),bounds=np.c_[l,u],method="highs")
    M=-z.ineqlin.marginals; L=len(A1); y=M[L:2*L]-M[:L]; mu=M[2*L] if k is not None else 0.
    return z.fun,y,mu
res=[]
for used in (0,1):
    for k in (range(11) if tri else [None]):
        if k is not None and k>hv@size: continue
        g,y,mu=cert(used,k); 
        N=10**6; r=lambda v:int(round(v*N/1.0))
        Y=[[0]*n for _ in range(n)]; Zm=[[0]*n for _ in range(n)]
        for u_,o in enumerate(O):
            for p in o: Y[p[0]][p[1]]=Y[p[1]][p[0]]=r(y[u_]*1e2); Zm[p[0]][p[1]]=Zm[p[1]][p[0]]=r(y[ne+u_]*1e2)
        res.append(dict(used=used,k=k,gap=g,Y=Y,Z=Zm,al=r(y[2*ne]*1e2),be=r(y[2*ne+1]*1e2),ka=r(y[2*ne+2]*1e2) if k is not None else 0,mu=max(0,r(mu*1e2))))
json.dump(dict(idx=idx,name=name,a=a,b=b,E=[list(map(int,e)) for e in E],cert=res),open(f"cert{idx}.json","w"))
print(idx,name,"gaps",[ (r_["used"],r_["k"],float("%.3g"%r_["gap"])) for r_ in res],flush=True)
