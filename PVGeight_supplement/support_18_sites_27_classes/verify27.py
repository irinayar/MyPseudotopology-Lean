# exact check of the certificates over all 24310 classes; integers only (numpy int64 / Python ints)
import json,sys,itertools,numpy as np
from fractions import Fraction as F
from math import lcm
import sympy as sp
n=18; C=[c for c in itertools.combinations(range(n),9) if 0 in c]; X=-np.ones((len(C),n),dtype=np.int64)
for i,c in enumerate(C): X[i,list(c)]=1
I,J=np.triu_indices(n,1); PP=X[:,I]*X[:,J]      # products
for idx in map(int,sys.argv[1:]):
    d=json.load(open(f"cert{idx}.json")); a,b=d["a"],d["b"]; c=np.array([1]*a+[-1]*b); A=np.zeros((n,n),dtype=np.int64)
    for i,j in d["E"]: A[i,j]=A[j,i]=1
    CX=28*np.eye(n,dtype=np.int64)-2+np.outer(c,c)+4*A; Q4=22*np.eye(n,dtype=np.int64)-3+4*np.outer(c,c)+16*A   # Q4 = 4Q
    assert (CX.sum(0)==0).all() and (Q4.sum(0)==0).all() and (np.diag(CX)==27).all() and (np.diag(Q4)==23).all()
    inv=sp.Matrix((Q4+4).tolist()).inv(); L=1
    for v in inv: L=lcm(L,int(v.q))
    IN=np.array([[int(inv[i,j]*L) for j in range(n)] for i in range(n)],dtype=np.int64); assert abs(IN).sum()<2**60
    val=np.einsum('ij,jk,ik->i',X,IN,X); assert val.min()>0            # x^T(4Q+4J)^-1 x = val/L ; q <= 1/(x^T Q^-1 x)= L/(4 val)
    N=10**6; qm=np.minimum((L*N)//(4*val)+1,N)
    e=np.einsum('ij,jk,ik->i',X,A,X); m=(e+12)//8; w=((X@c)**2-4)//32; isc=(abs(X@c)==18); assert isc.sum()==1
    k6=[r["k"] for r in d["cert"]][0] is not None
    hv=(m==6)&~isc if k6 else np.zeros(len(X),bool); top=sorted(w[hv].tolist(),reverse=True)
    if k6:   # two heavy classes have product +-6
        H=X[hv]; G=abs(H@H.T); assert all(G[i,j]==(18 if i==j else 6) for i in range(len(H)) for j in range(len(H)))
    need=[(u,k) for u in (0,1) for k in (range(int(hv.sum())+1) if k6 else [None])]; assert [(r["used"],r["k"]) for r in d["cert"]]==need
    worst=None
    for r in d["cert"]:
        k=r["k"] or 0; W=sum(top[:k]); Y=np.array(r["Y"],dtype=np.int64); Z=np.array(r["Z"],dtype=np.int64); mu=r["mu"]
        al=PP@Y[I,J]+r["al"]+r["ka"]*hv; be=PP@Z[I,J]+r["be"]-mu*(9+k)*hv-mu*W*isc
        t=[int(x)*N+int(q)*max(0,int(y)) for x,y,q in zip(al,be,qm)]
        ub=sum(max(0,v) for v,s in zip(t,isc) if not s)+(t[int(np.argmax(isc))] if r["used"] else 0)+mu*(7*k+W)*N
        rhs=N*(int((Y[I,J]*CX[I,J]).sum())+27*r["al"]+r["ka"]*k)+N//4*(int((Z[I,J]*Q4[I,J]).sum())+23*r["be"])
        gap=F(rhs-ub,N*10**8); assert mu>=0
        if worst is None or gap<worst[0]: worst=(gap,r["used"],r["k"])
        if gap<=0: print("FAIL",idx,r["used"],r["k"],float(gap))
    print(idx,d["name"],"certificates",len(need),"smallest margin",round(float(worst[0]),4),worst[1:],"OK" if worst[0]>0 else "BAD",flush=True)
