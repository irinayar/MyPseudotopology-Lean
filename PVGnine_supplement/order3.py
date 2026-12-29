# order-3 automorphisms of the 569 structures: which cycle counts c occur (sites in one block may be rotated freely)
import json,collections
DIR='../PVGeight_supplement/support_18_sites_28_classes'
D=json.load(open(DIR+'/structures_18.json')); L=json.load(open(DIR+'/left_after.json'))
def auts(z,p,adj):
    # block permutations pi with pi^3=1 preserving part, size, adjacency: returns set of (number of moved block triples weighted by size, fixed blocks sizes)
    m=len(z); inv=[(p[i],z[i],len(adj[i]),tuple(sorted((p[j],z[j]) for j in adj[i]))) for i in range(m)]
    out=set(); im=[-1]*m
    def ok(new):
        for i in new:
            for j in range(m):
                if im[j]>=0 and ((j in adj[i])!=(im[j] in adj[im[i]])): return False
        return True
    def rec():
        i=next((k for k in range(m) if im[k]<0),None)
        if i is None:
            mv=sum(z[k] for k in range(m) if im[k]!=k)//3
            fx=tuple(sorted(z[k]//3 for k in range(m) if im[k]==k))
            out.add((mv,sum(fx))); return
        im[i]=i
        if ok([i]): rec()
        im[i]=-1
        c=[k for k in range(i+1,m) if im[k]<0 and inv[k]==inv[i]]
        for a in c:
            for b in c:
                if a!=b:
                    im[i],im[a],im[b]=a,b,i
                    if ok([i,a,b]): rec()
                    im[i]=im[a]=im[b]=-1
    rec(); return out
K=collections.Counter(); res={}
for num in L:
    d,p,z,E,Y=D[num]; adj=[set() for _ in z]
    for a,b in E: adj[a].add(b); adj[b].add(a)
    o=auts(z,p,adj)                     # mv: cycles moving blocks (S=0 or -1), rot: cycles that may be added inside fixed blocks (S=1)
    best=max(m+r for m,r in o); types=set()
    if any(m==0 and r>=1 for m,r in o) : types.add(6)
    for a,c in((7,2),(8,3),(9,4)):
        if best>=c: types.add(a)
    res[num]=(sorted(types),best,max(z)); K[tuple(sorted(types))]+=1
print(len(L),K); print(collections.Counter((r[1]) for r in res.values())); print('block sizes',collections.Counter(r[2] for r in res.values()))
json.dump(res,open('order3.json','w'))
