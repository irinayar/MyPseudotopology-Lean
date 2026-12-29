# independent check of order3.py on the 18x18 site matrices
import json
DIR='../PVGeight_supplement/support_18_sites_28_classes'
D=json.load(open(DIR+'/structures_18.json')); res=json.load(open('order3.json')); bad=0
for num,(ty,best,_) in res.items():
    d,p,z,E,Y=D[int(num)]; lab=[b for b,k in enumerate(z) for _ in range(k)]; J={frozenset(e) for e in E}
    M=[[9 if u==v else (5 if p[lab[u]]!=p[lab[v]] else 0)+(1 if lab[u]==lab[v] else 0 if frozenset((lab[u],lab[v])) not in J else (-1 if p[lab[u]]==p[lab[v]] else 1)) for v in range(18)] for u in range(18)]
    assert len(lab)==18; A=[i for i in range(18) if p[lab[i]]=='A']; assert len(A)==9+d
    for u in range(18):
        s=sum(M[u][v]-(5 if p[lab[u]]!=p[lab[v]] else 0) for v in range(18) if v!=u); assert s==(-(5+d)//2 if u in A else -(5-d)//2)
    sig=[tuple(sorted(r)) for r in M]; im={}; top=[0]
    def ok(new): return all(M[i][j]==M[im[i]][im[j]] for i in new for j in im)
    def rec(c):
        free=[k for k in range(18) if k not in im]
        if c+len(free)//3<=top[0]: return
        if not free: top[0]=max(top[0],c); return
        i=free[0]
        for a in free[1:]:
            if sig[a]!=sig[i]: continue
            for b in free[1:]:
                if b!=a and sig[b]==sig[i]:
                    im[i],im[a],im[b]=a,b,i
                    if ok([i,a,b]): rec(c+1)
                    del im[i],im[a],im[b]
        im[i]=i
        if ok([i]): rec(c)
        del im[i]
    rec(0); assert (6 in ty)==(max(z)>=3); bad+=top[0]!=best
print(len(res),'disagreements',bad)
