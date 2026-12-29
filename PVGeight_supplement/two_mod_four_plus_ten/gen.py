# r=n+9: which coloured graphs U are possible? necessary: Q=kI+c c^T-(1-e)J+4U >=0. Search by growing the closed neighbourhood structure:
# list all connected coloured graphs on <=6 vertices with least eigenvalue of Q-restriction >=0 (n large: e=0 worst case kappa->6 is weakest)
import networkx as nx,numpy as np,itertools
from networkx.generators.atlas import graph_atlas_g
def ok(A,col,n):
    e=4/(n-2);k=6-2*e;c=np.array(col);m=len(c)
    return np.linalg.eigvalsh(k*np.eye(m)+np.outer(c,c)-(1-e)+4*A)[0]>-1e-9
for n in (22,26,30,50,1000):
    cnt={};forb=[]
    for G in graph_atlas_g():
        m=G.number_of_nodes()
        if m<2 or m>5 or not nx.is_connected(G): continue
        A=nx.to_numpy_array(G); seen=set()
        for s in itertools.product((1,-1),repeat=m):
            if ok(A,s,n): cnt[m]=cnt.get(m,0)+1
            elif m<=4: forb.append((m,sorted(G.edges()),s))
    print(n,cnt,len(forb))
    if n in(22,1000):
        for f in forb: 
            if f[2][0]==1: print("  ",f)
