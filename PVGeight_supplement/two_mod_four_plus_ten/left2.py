import numpy as np, itertools
def Q(n,szA,szB,adj):
    e=4/(n-2);k=6-2*e
    lab=[('A',i) for i,s in enumerate(szA) for _ in range(s)]+[('B',i) for i,s in enumerate(szB) for _ in range(s)]
    assert len(lab)==n
    U=np.zeros((n,n))
    for x in range(n):
        for y in range(n):
            if x!=y:
                a,b=lab[x],lab[y]
                if a==b: U[x,y]=1
                elif a[0]!=b[0]:
                    p,q=(a[1],b[1]) if a[0]=='A' else (b[1],a[1])
                    U[x,y]=(p,q) in adj
    c=np.array([1 if l[0]=='A' else -1 for l in lab])
    return k*np.eye(n)+np.outer(c,c)-(1-e)+4*U,lab,U
def show(name,*a):
    q,lab,U=Q(*a); w,v=np.linalg.eigh(q); x=v[:,0]/abs(v[:,0]).max(); d={}
    for l,z in zip(lab,x): d[l]=round(z,2)
    print(name,"degrees",sorted(set((l[0],int(s)) for l,s in zip(lab,U.sum(0)))),"min",round(w[0],4),d)
show("22a",22,[2]*5+[1]*3,[1]*4+[5],{(0,0),(1,0),(2,1),(3,2),(4,3),(5,1),(5,2),(6,1),(6,3),(7,2),(7,3)})
show("30",30,[3]*6+[1],[1]*3+[8],{(0,0),(1,0),(2,1),(3,1),(4,2),(5,2),(6,0),(6,1),(6,2)})
P=list(itertools.combinations(range(4),2)); worst=-9;cnt=0
for ks in ((1,1,0,0),(2,0,0,0)):
    for ch in itertools.combinations_with_replacement(P,6):
        if [sum(b in p for p in ch) for b in range(4)]!=[4-2*k for k in ks]: continue
        adj={(3+i,b) for i,p in enumerate(ch) for b in p}; o=0
        for b,k in enumerate(ks):
            for _ in range(k): adj.add((1+o,b)); o+=1
        q,lab,U=Q(22,[3,2,2]+[1]*6,[1]*4+[5],adj); w=np.linalg.eigvalsh(q)[0]; cnt+=1; worst=max(worst,w); print(ks,ch,round(w,3))
print("22b graphs",cnt,"largest least eigenvalue",worst)
