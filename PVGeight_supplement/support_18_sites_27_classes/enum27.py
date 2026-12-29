import itertools,numpy as np
from collections import defaultdict
def Q(word,ed):
    s=np.array([1 if ch=="A" else -1 for ch in word]); M=5.5*np.eye(len(word))-.75+np.outer(s,s)
    for i,j in ed: M[i,j]+=4;M[j,i]+=4
    return M
ok=[];near=[];cnt=0
for L in range(3,19):
    seen=set(); ed=[(i,(i+1)%L) for i in range(L)]
    for v in range(1<<L):
        z=bin(v).count("1")
        if z>9 or L-z>9 or v in seen: continue
        r=v; rv=int(format(v,f"0{L}b")[::-1],2)
        for _ in range(L):
            r=((r<<1)|(r>>(L-1)))&((1<<L)-1); rv=((rv<<1)|(rv>>(L-1)))&((1<<L)-1); seen.add(r); seen.add(rv)
        w=format(v,f"0{L}b").replace("0","A").replace("1","B"); cnt+=1; l=np.linalg.eigvalsh(Q(w,ed))[0]
        (ok if l>-1e-9 else near).append((w,l))
print("coloured cycles",cnt,"allowed",[w for w,_ in ok],"largest negative eigenvalue among the rest",max(l for _,l in near))
cy=[w for w,_ in ok]; good=[];bad=[]
def rec(i,a,b,cur):
    if a==b==0:
        w="".join(cur); ed=[];o=0
        for c in cur: ed+=[(o+i,o+(i+1)%len(c)) for i in range(len(c))]; o+=len(c)
        l=np.linalg.eigvalsh(Q(w,ed))[0]; (good if l>-1e-9 else bad).append(("+".join(cur),l)); return
    for j in range(i,len(cy)):
        x,y=cy[j].count("A"),cy[j].count("B")
        if x<=a and y<=b: rec(j,a-x,b-y,cur+[cy[j]])
rec(0,9,9,[]); print(len(good),good); print(len(bad),bad)
# case (7,11): integer vectors with negative form
def small(name,word,ed):
    M=Q(word,ed); l,V=np.linalg.eigh(M); v=V[:,0]; best=None
    for s in np.arange(1,12,.25):
        u=np.round(v/abs(v).max()*s); q=u@M@u
        if q<-1e-9: best=(u.astype(int).tolist(),q); break
    print(name,word,"least eigenvalue",round(l[0],4),"witness",best)
small("AAA path in A","AAA",[(0,1),(1,2)])
small("a with two leaves","ABB",[(0,1),(0,2)])
small("edge aa with leaves","AABB",[(0,1),(0,2),(1,3)])
for t in (1,2,3): 
    k=t; lv=4-k; ed=list(itertools.combinations(range(k),2)); q=k
    for v in range(k):
        for _ in range(lv): ed.append((v,q)); q+=1
    small(f"clique {k}","A"*k+"B"*(q-k),ed)
