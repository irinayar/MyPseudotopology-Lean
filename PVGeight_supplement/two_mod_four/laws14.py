import json,numpy as np,networkx as nx
from fractions import Fraction as F
for d in json.load(open("run1_found14.json")):
    x=[];q=[];M=F(12,13*16)
    for orb,w in d[6]:
        for v in orb: x.append([1 if v>>i&1 else -1 for i in range(14)]); q.append(1-F(w).limit_denominator(5000)/M)
    X=np.array(x); r=len(X); G=X.T@X; U=(G+2)//4*(1-np.eye(14,dtype=int)); 
    ok=(G==(r+2)*np.eye(14)-2+4*U).all(); H=nx.from_numpy_array(U); 
    Q=sum(np.array([[qq*int(a*b) for b in u] for a in u],dtype=object) for qq,u in zip(q,X))
    kap=6-F(8,12); J=1-F(4,12)
    okq=all(Q[i][j]==(kap if i==j else 0)-J+4*int(U[i][j]) for i in range(14) for j in range(14))
    print(r,"rows ok",ok,"U components",sorted(map(len,nx.connected_components(H))),"weighted ok",okq,"min q",min(q),"row sums",set(U.sum(0)))
