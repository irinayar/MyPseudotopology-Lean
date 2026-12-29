# as g6c, but equal graphs are recognised by colour refinement and an isomorphism test (no canonical form): fast for graphs with many symmetries
import sys,time; sys.path.insert(0,".")
from multiprocessing import Pool
import g6
from g1 import psd,mat
def col(c,adj):
    n=len(c); nb=[[j for j in range(n) if adj[i]>>j&1] for i in range(n)]; h=[hash((x,len(nb[i]))) for i,x in enumerate(c)]
    for _ in range(4): h=[hash((h[i],tuple(sorted(h[j] for j in nb[i])))) for i in range(n)]
    return h
def iso(a,ha,b,hb):
    n=len(ha); A,B=a[1],b[1]; order=[]; left=set(range(n))
    cnt={x:ha.count(x) for x in ha}
    while left:   # connected order, rare colours first
        i=min(left,key=lambda i:(-sum(1 for j in order if A[i]>>j&1),cnt[ha[i]],i)); order.append(i); left.remove(i)
    mp={}; used=[0]*n
    def rec(q):
        if q==n: return True
        i=order[q]
        for j in range(n):
            if not used[j] and ha[i]==hb[j] and all((A[i]>>x&1)==(B[y]>>j&1) for x,y in mp.items()):
                used[j]=1; mp[i]=j
                if rec(q+1): return True
                used[j]=0; del mp[i]
        return False
    return rec(0)
def put(d,g):
    h=col(*g); k=(len(h),hash(tuple(sorted(h)))); l=d.setdefault(k,[])
    if any(iso(g,h,x,hx) for x,hx in l): return False
    l.append((g,h)); return True
def part(a):
    z,cn,v,need=a; d={}; c,adj=z; k=len(c)
    for s in g6.ext(z,cn,v,need): put(d,(tuple(c)+(cn,),tuple([x|((1<<k) if s>>i&1 else 0) for i,x in enumerate(adj)]+[s])))
    return [g for l in d.values() for g,_ in l if psd(mat(g[1],g[0],v))]
if __name__=="__main__":
    v=int(sys.argv[1]); w=int(sys.argv[2]); t0=time.time(); out=open("GD%d.txt"%v,"w"); tot=0
    with Pool(w) as p:
        lvl=[((1,),(0,))]; L=[]
        while lvl:
            L+=[z for z in lvl if len(z[0])>=3]; d={}
            for s in p.imap_unordered(part,[(z,1,v,True) for z in lvl]):
                for g in s: put(d,g)
            lvl=[g for l in d.values() for g,_ in l]
        print("graphs of A",len(L),round(time.time()-t0,1),flush=True)
        # all starting graphs together, level by level; graphs with different A are different anyway
        lvl=L
        lvls={}
        for z in L: lvls.setdefault(len(z[0]),[]).append(z)
        k=3; cur=[]
        while cur or any(q>=k for q in lvls):
            cur=cur+lvls.get(k,[]); tot+=len(cur); out.write("".join(repr(x)+"\n" for x in cur)); print("blocks",k,"graphs",len(cur),round(time.time()-t0,1),flush=True)
            d={}
            for s in p.imap_unordered(part,[(z,-1,v,False) for z in cur],chunksize=2):
                for g in s: put(d,g)
            cur=[g for l in d.values() for g,_ in l]; k+=1
    out.close(); print("complete",tot,round(time.time()-t0,1),flush=True)
