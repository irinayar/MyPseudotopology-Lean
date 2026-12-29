# r=27 on 18 sites: all graphs U allowed by the degree conditions and Q >= 0
import itertools, numpy as np, networkx as nx, pickle
from collections import Counter
def Qm(a,b,edges,k=5.5):
    n=a+b; s=np.array([1]*a+[0]*b); same=np.equal.outer(s,s)
    Q=k*np.eye(n)+np.where(same,.25,-1.75)
    for i,j in edges: Q[i,j]+=4; Q[j,i]+=4
    return Q
def comp_ok(word,edges):   # principal submatrix of one component, letters A/B
    n=len(word); s=np.array([c=="A" for c in word]); Q=5.5*np.eye(n)+np.where(np.equal.outer(s,s),.25,-1.75)
    for i,j in edges: Q[i,j]+=4; Q[j,i]+=4
    return np.linalg.eigvalsh(Q)[0]>-1e-9
out=[]
# case (9,9): 2-regular, unions of cycles
cyc=[]
for L in range(3,19):
    seen=set()
    for w in itertools.product("AB",repeat=L):
        w="".join(w)
        if w.count("A")>9 or w.count("B")>9: continue
        if L>3 and ("AAA" in w+w[:2] or "BBB" in w+w[:2]): continue
        c=min(min(w[i:]+w[:i],(w[i:]+w[:i])[::-1]) for i in range(L))
        if c in seen: continue
        seen.add(c)
        if comp_ok(c,[(i,(i+1)%L) for i in range(L)]): cyc.append(c)
print("cycles allowed:",Counter(map(len,cyc)),cyc[:20])
def rec(i,a,b,cur):
    if a==0 and b==0: yield list(cur); return
    for j in range(i,len(cyc)):
        x,y=cyc[j].count("A"),cyc[j].count("B")
        if x<=a and y<=b: yield from rec(j,a-x,b-y,cur+[cyc[j]])
def build(a,b,comps):
    ia,ib=iter(range(a)),iter(range(a,a+b)); E=[]
    for w,ed in comps:
        v=[next(ia) if c=="A" else next(ib) for c in w]; E+=[(v[i],v[j]) for i,j in ed]
    return E
tot=0
for sol in rec(0,9,9,[]):
    tot+=1; E=build(9,9,[(w,[(i,(i+1)%len(w)) for i in range(len(w))]) for w in sol])
    ev=np.linalg.eigvalsh(Qm(9,9,E))
    if ev[0]>-1e-9: out.append((9,9,E,"+".join(sol)))
print("(9,9): combinations",tot,"with Q>=0:",len(out)); 
# case (7,11): A cliques sizes<=4, 3-(k-1) leaves in B at each vertex, the other B vertices paired
def parts(n,mx):
    if n==0: yield []; return
    for k in range(min(n,mx),0,-1):
        for r in parts(n-k,k): yield [k]+r
for p in parts(7,4):
    lv=sum(k*(4-k) for k in p); rest=11-lv
    if rest<0 or rest%2: continue
    comps=[]
    for k in p:
        ed=list(itertools.combinations(range(k),2)); nx_=k
        for v in range(k):
            for _ in range(4-k): ed.append((v,nx_)); nx_+=1
        comps.append(("A"*k+"B"*(nx_-k),ed))
    comps+=[("BB",[(0,1)])]*(rest//2); E=build(7,11,comps); ev=np.linalg.eigvalsh(Qm(7,11,E))
    print("(7,11)",p,"leaves",lv,"min eig",round(ev[0],4)); 
    if ev[0]>-1e-9: out.append((7,11,E,str(p)))
E=list(itertools.combinations(range(5),2)); ev=np.linalg.eigvalsh(Qm(5,13,E)); print("(5,13)",ev[0]); out.append((5,13,E,"K5"))
pickle.dump(out,open("u27.pkl","wb")); print(len(out)); print(Counter(o[3] for o in out).most_common(60))
