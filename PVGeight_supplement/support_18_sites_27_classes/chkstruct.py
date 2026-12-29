# checks: G and Q-frame for U = disjoint K_t; parameters; least eigenvalues of small graphs
from fractions import Fraction as F
import networkx as nx, numpy as np, itertools
ok=[]
for n in range(10,4000,4):
    d=(n-10)//4; t=d+1
    if n%t==0: ok.append((n,t,n//t))
print(ok)
# regular simple graphs of degree d on n vertices with 4*lam_min >= -(6-8/(n-2)) : brute check for tiny analogues via networkx atlas (<=7 vertices)
from networkx.generators.atlas import graph_atlas_g
bad=0
for G in graph_atlas_g():
    if G.number_of_nodes()<2 or not nx.is_connected(G): continue
    l=min(np.linalg.eigvalsh(nx.to_numpy_array(G)))
    comp=G.number_of_edges()==G.number_of_nodes()*(G.number_of_nodes()-1)//2
    reg=len(set(dict(G.degree()).values()))==1
    if l>-1.5+1e-9 and reg and not comp: bad+=1
print("connected regular noncomplete graphs on <=7 vertices with least eigenvalue > -3/2:",bad)
