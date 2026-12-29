import numpy as np,itertools,sys,time
import networkx as nx
coll=[0]
def minev(sz,col,H,n):   # least eigenvalue of Q on class-constant vectors, normalised basis (classes sizes sz, colours col, class graph H)
    e=4/(n-2);k=6-2*e;s=np.sqrt(np.array(sz,float));c=np.array(col);m=len(sz)
    M=(k-4)*np.eye(m)+np.outer(s,s)*(np.outer(c,c)-(1-e)+4*np.eye(m)+4*np.array(H))
    return np.linalg.eigvalsh(M)[0]
def canon(sz,col,H):
    m=len(sz); inv=[(col[i],sz[i],tuple(sorted((col[j],sz[j]) for j in range(m) if H[i][j]))) for i in range(m)]
    # refine then brute over ties (small m)
    for _ in range(3): inv=[(inv[i],tuple(sorted(inv[j] for j in range(m) if H[i][j]))) for i in range(m)]
    return tuple(sorted(map(str,inv)))
def components(D,E,n):
    # classes: colour A needs size+nbr sizes = D, B: = E ; both total sizes bounded by a,b
    a,b=2*E+3,2*D+3; T={1:D,-1:E}; res=[]; seen={}; start=time.time()
    def rec(sz,col,H):
        if time.time()-start>25: raise TimeoutError
        m=len(sz)
        if minev(sz,col,H,n)<-1e-9: return
        if sum(s for s,c in zip(sz,col) if c==1)>a or sum(s for s,c in zip(sz,col) if c==-1)>b: return
        need=[T[col[i]]-sz[i]-sum(sz[j] for j in range(m) if H[i][j]) for i in range(m)]
        if min(need)<0: return
        key=(canon(sz,col,H),tuple(sorted(zip(col,sz,need))))
        # equal invariants do not prove isomorphism: compare the graphs themselves
        G=nx.Graph(); G.add_nodes_from((i,{"k":(col[i],sz[i])}) for i in range(m)); G.add_edges_from((i,j) for i in range(m) for j in range(i) if H[i][j])
        old=seen.setdefault(key,[])
        if any(nx.is_isomorphic(G,K,node_match=lambda x,y:x["k"]==y["k"]) for K in old): return
        if old: coll[0]+=1
        old.append(G)
        if max(need)==0: res.append((sz,col,H)); return
        i=next(i for i in range(m) if need[i]>0)     # add one new neighbour class of i, with any set of further neighbours
        oth=[j for j in range(m) if col[j]==col[i] and j!=i and need[j]>0]
        for s in range(1,need[i]+1):
            for r in range(len(oth)+1):
                for sub in itertools.combinations(oth,r):
                    if any(need[j]<s for j in sub): continue
                    N=set(sub)|{i}
                    if s+sum(sz[j] for j in N)>T[-col[i]]: continue
                    H2=[row+[1 if x in N else 0] for x,row in enumerate(H)]+[[1 if x in N else 0 for x in range(m)]+[0]]
                    rec(sz+[s],col+[-col[i]],H2)
    for c in (1,-1):
        for s in range(1,T[c]+1): rec([s],[c],[[0]])
    return res
def full(n,verbose=1):
    out=[]
    for E in range(1,(n-6)//4+1):
        D=(n-6)//2-E; a,b=2*E+3,2*D+3
        try: cs=components(D,E,n)
        except TimeoutError: print(n,"D,E",D,E,"TIMEOUT",flush=True); continue
        w=[(sum(s for s,c in zip(z,k) if c==1),sum(s for s,c in zip(z,k) if c==-1)) for z,k,H in cs]
        sols=[]
        def cov(i,x,y,cur):
            if x==0 and y==0: sols.append(list(cur)); return
            for j in range(i,len(cs)):
                if w[j][0]<=x and w[j][1]<=y:
                    N=cur+[j]; sz=[];col=[];bl=[]
                    for t in N: sz+=cs[t][0];col+=cs[t][1]
                    m=len(sz);H=np.zeros((m,m));o=0
                    for t in N: k=len(cs[t][0]);H[o:o+k,o:o+k]=cs[t][2];o+=k
                    if minev(sz,col,H,n)<-1e-9: continue
                    cov(j,x-w[j][0],y-w[j][1],N)
        cov(0,a,b,[])
        for s in sols: out.append((n,D,E,[("".join(("A" if c==1 else "B")+str(z) for z,c in zip(cs[t][0],cs[t][1])),int(np.array(cs[t][2]).sum()//2)) for t in s]))
    return out
if __name__=="__main__":
    for n in map(int,sys.argv[1:]):
        t=time.time(); o=full(n)
        print("n",n,"structures",len(o),round(time.time()-t,1),"s")
        for x in o[:12]: print("   ",x[1:],flush=True)
