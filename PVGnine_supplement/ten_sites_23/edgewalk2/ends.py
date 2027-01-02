# For each 18-pattern vertex law T of T18.json: find every set of 4 outside patterns whose images in
# Q^45/span(a_T) have a relation with all coefficients > 0 (a 22-pattern law, an edge of the polytope of laws),
# walk along the edge to its other end, and record that vertex (exact arithmetic).
# Then classify all vertices up to permutations of the 10 sites and the change of all signs.
import itertools,json,sys,random
sys.path.insert(0,'.')
import numpy as np
import networkx as nx
from networkx.algorithms import isomorphism as iso
from fractions import Fraction as F
from exact23 import V,A,quotient,rank_rel,positive_combo
P=1000003; D=9
def law(S):
    # unique law with support in S: solve sum_x w_x a_x = (2/9,...,2/9) exactly
    rels=rank_rel([[r[x] for r in A] for x in S]+[[F(-2,9)]*45])
    assert len(rels)==1
    v=rels[0]; return [x/v[-1] for x in v[:-1]]
def inv_table():
    I=np.zeros(P,dtype=np.int64); I[1]=1
    for a in range(2,P): I[a]=(P-(P//a)*I[P%a]%P)%P
    return I
INV=inv_table()
def fours(T,seed):
    Q=quotient(T); out=[c for c in range(252) if c not in T]; N=len(Q)
    rng=random.Random(seed)
    R=[[rng.randrange(P) for _ in range(len(Q[0]))] for _ in range(D)]
    X=np.array([[sum(a*b for a,b in zip(R[d],q))%P for d in range(D)] for q in Q],dtype=np.int64)
    Wt=np.array([rng.randrange(1,1<<23) for _ in range(D)],dtype=np.int64)
    def elim(Y,i):
        nz=np.flatnonzero(Y[i]); assert len(nz); a=nz[0]; b=INV[Y[i,a]]; Z=Y.copy()
        c=(Z[:,a]*b)%P; Z=(Z-(c[:,None]*Y[i][None,:])%P)%P; return Z
    cand=set()
    for i in range(N):
        Y1=elim(X,i)
        for j in range(i+1,N):
            Y2=elim(Y1,j); ks=np.arange(j+1,N); Z=Y2[j+1:]
            nz=Z!=0; assert nz.any(axis=1).all()        # every three images independent mod p
            f=nz.argmax(axis=1); Zn=(Z*INV[Z[np.arange(len(Z)),f]][:,None])%P
            key=(Zn*Wt).sum(axis=1)
            o=np.argsort(key,kind='stable'); ks,key=ks[o],key[o]
            st=np.flatnonzero(np.r_[True,key[1:]!=key[:-1]]); en=np.r_[st[1:],len(key)]
            for s,e in zip(st,en):
                for k,l in itertools.combinations(sorted(ks[s:e]),2): cand.add((i,j,k,l))
    pos=[]
    for c in sorted(cand):
        r=rank_rel([Q[x] for x in c])
        if r and positive_combo(r): pos.append(tuple(out[x] for x in c))
    return len(cand),pos
def endpoint(T,Pq):
    S=list(T)+list(Pq)
    rels=rank_rel([[r[x] for r in A] for x in S]); assert len(rels)==1
    d=rels[0]
    if d[-1]<0: d=[-x for x in d]
    assert all(x>0 for x in d[18:])
    w=law(T)+[F(0)]*4
    t=min(-w[i]/d[i] for i in range(22) if d[i]<0)
    u=[w[i]+t*d[i] for i in range(22)]; assert min(u)>=0
    E=sorted(S[i] for i in range(22) if u[i]!=0)
    return E,{S[i]:u[i] for i in range(22) if u[i]!=0}
def graph(S,comp=False):
    G=nx.Graph(); G.add_nodes_from(range(10),t=0)
    for b,x in enumerate(S):
        G.add_node(10+b,t=1)
        for s in (set(range(10))-set(V[x]) if comp else V[x]): G.add_edge(s,10+b)
    return G
nm=iso.categorical_node_match('t',None)
def equiv(S1,S2):
    if len(S1)!=len(S2): return False
    G=graph(S1); return nx.is_isomorphic(G,graph(S2),node_match=nm) or nx.is_isomorphic(G,graph(S2,True),node_match=nm)
def equiv_perm(S1,S2):
    return len(S1)==len(S2) and nx.is_isomorphic(graph(S1),graph(S2),node_match=nm)
if __name__=='__main__':
    Ts=json.load(open('T18.json')); cat=json.load(open('vert_1.json'))+json.load(open('vert_2.json'))
    res={'edges':[]}
    for w,T in enumerate(Ts):
        nc,pos=fours(T,777+w)
        print('support',w,'candidates',nc,'positive fours',len(pos),flush=True)
        for Pq in pos:
            E,u=endpoint(T,Pq)
            # check the endpoint is a law: all pair probabilities 2/9
            for r in A: assert sum(r[x]*p for x,p in u.items())==F(2,9)
            res['edges'].append({'from':w,'add':list(Pq),'end':E,'weights':{str(k):str(v) for k,v in u.items()}})
    ends=[e['end'] for e in res['edges']]
    print('endpoints',len(ends),'distinct labelled',len({tuple(e) for e in ends}),'sizes',sorted({len(e) for e in ends}),flush=True)
    json.dump(res,open('ends_edges.json','w'))
    if 'noclass' in sys.argv: sys.exit()
    # every endpoint is a vertex: its support vectors are independent
    for e in ends: assert not rank_rel([[r[x] for r in A] for x in e])
    # classes up to permutation and up to permutation + sign change
    for name,eq in (('perm',equiv_perm),('perm+sign',equiv)):
        reps=[]
        for e in ends:
            if not any(eq(e,r) for r in reps): reps.append(e)
        new=[r for r in reps if not any(eq(r,c) for c in cat)]
        print(name,'classes',len(reps),'not in catalogue',len(new),flush=True)
        res[name]={'reps':reps,'new':new}
    json.dump(res,open('ends_out.json','w'))
    json.dump(res['perm+sign']['new'],open('T18new.json','w'))
