import json,collections,networkx as nx
from networkx.algorithms.isomorphism import categorical_node_match
J=json.load(open("structures_18.json")); B=collections.defaultdict(list); dup=0
for d,P,Z,E,Y in J:
    G=nx.Graph(); [G.add_node(i,c=f"{P[i]}{Z[i]}") for i in range(len(Z))]; G.add_edges_from(E); B[d,nx.weisfeiler_lehman_graph_hash(G,node_attr="c",iterations=4)].append(G)
for L in B.values():
    for i in range(len(L)):
        for j in range(i): dup+=nx.is_isomorphic(L[i],L[j],node_match=categorical_node_match("c",0))
print("structures",len(J),"classes of the hash",len(B),"isomorphic pairs",dup)
