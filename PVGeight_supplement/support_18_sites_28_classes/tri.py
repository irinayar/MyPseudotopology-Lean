# which of the 3581 structures have three pairwise joined blocks (triangle rule), and which have a negative triple budget
import json,itertools,collections
D=json.load(open('structures_18.json')); T=[];K=collections.Counter()
for num,(d,p,z,E,Y) in enumerate(D):
    J={frozenset(e) for e in E}
    t=any(frozenset((a,b)) in J and frozenset((a,c)) in J and frozenset((b,c)) in J for a,b,c in itertools.combinations(range(len(z)),3))
    lab=sum(([b]*k for b,k in enumerate(z)),[]); c=[1 if p[b]=='A' else -1 for b in lab]
    M=[[4*(28 if u==v else 4*(1 if lab[u]==lab[v] else -c[u]*c[v] if frozenset((lab[u],lab[v])) in J else 0)-1+c[u]*c[v])-90*(u==v)+5 for v in range(18)] for u in range(18)]
    n=min(27+a*M[i][j]+b*M[i][k]+a*b*M[j][k] for i,j,k in itertools.combinations(range(18),3) for a in(1,-1) for b in(1,-1))<0
    assert t==n; 
    if t: T.append(num); K[d,'old' if Y else 'left']+=1
d15=set(json.load(open('d15.json'))); print(len(T),sorted(K.items()),len(set(T)&d15))
