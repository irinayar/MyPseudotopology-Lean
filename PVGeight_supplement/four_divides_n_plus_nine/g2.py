# as g1, with the stronger test: for integer b, sum over x of d_x (b.x)^2 >= T if sum(b) is odd (T=5+1/v), and >=0 always.
import sys,time,numpy as np
from itertools import product
sys.path.insert(0,".")
from g1 import canon,psd,mat,tri_free_sets
BB={}
def Bm(k):
    if k not in BB: BB[k]=np.array(list(product((-1,0,1),repeat=k)),dtype=np.int32).reshape(-1,k)
    return BB[k]
def ext(z,cn,v,need=False):
    """all vertices of colour cn that can be added to the coloured graph z"""
    c,adj=z;k=len(c);B=Bm(k);A=np.array([[adj[i]>>j&1 for j in range(k)] for i in range(k)],dtype=np.int32).reshape(k,k)
    ca=np.array(c);S=B.sum(1);C=B@ca
    q=(B*B).sum(1)-((B@A)*B).sum(1)
    base=4*v*(q+1)+v*(S+1)**2+(C+cn)**2          # without the edges at the new vertex
    low=np.where((S+1)%2!=0,5*v+1,0)
    sets=[s for s in tri_free_sets(adj) if s or not need]
    N=np.array([[s>>j&1 for j in range(k)] for s in sets],dtype=np.int32)
    for i in range(0,len(sets),64):
        E=B@N[i:i+64].T
        ok=((base-low)[:,None]>=8*v*E).all(0)
        for s in np.array(sets,dtype=object)[i:i+64][ok]: yield s
def add(z,s,cn):
    c,adj=z;k=len(c); return canon([x|((1<<k) if s>>i&1 else 0) for i,x in enumerate(adj)]+[s],list(c)+[cn])
def listA(v,lim=50):
    t0=time.time();lvl={canon([0],[1])};out=[]
    while lvl:
        out+=lvl; print(" A blocks",len(next(iter(lvl))[0]),"graphs",len(lvl),round(time.time()-t0,1),flush=True)
        nx=set()
        for z in lvl:
            for s in ext(z,1,v,True):
                w=add(z,s,1)
                if w not in nx and psd(mat(w[1],w[0],v)): nx.add(w)
        lvl=nx
        if time.time()-t0>lim: print("stopped"); break
    return out
if __name__=="__main__":
    v=int(sys.argv[1]); L=listA(v); open("A%d.txt"%v,"w").write(repr(L))
