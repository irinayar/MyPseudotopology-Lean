# all graphs for every nu >= v0 at once (the condition is weakest for the smallest nu): first the part A (connected), then the vertices of B.
import sys,time,os,numpy as np
sys.path.insert(0,".")
from itertools import product,combinations
from g1 import canon,psd,mat,tri_free_sets
V={}
def vec(k):
    """test vectors in stages: at most 3 nonzero entries, then 4 and 5, (6 and 7 for k<=9)"""
    if k not in V:
        st=[]
        for hs in ((0,1,2,3),(4,),(5,),(6,7) if k<=9 else ()):
            r=[]
            for h in hs:
                if h>k: continue
                P=np.array(list(product((1,-1),repeat=h)),dtype=np.float32) if h else np.zeros((1,0),np.float32)
                for S in combinations(range(k),h):
                    z=np.zeros((len(P),k),np.float32); z[:,list(S)]=P; r.append(z)
            if r: st.append(np.vstack(r))
        V[k]=st
    return V[k]
def ext(z,cn,v,need=False):
    c,adj=z;k=len(c);A=np.array([[adj[i]>>j&1 for j in range(k)] for i in range(k)],dtype=np.float32); ca=np.array(c,dtype=np.float32)
    sets=[s for s in tri_free_sets(adj) if s or not need]
    if not sets: return []
    N=np.array([[s>>j&1 for j in range(k)] for s in sets],dtype=np.float32)
    for B in vec(k):
        S=B.sum(1);q=(B*B).sum(1)-((B@A)*B).sum(1)
        room=(4*v*(q+1)+v*(S+1)**2+(B@ca+cn)**2-np.where((S+1)%2!=0,5*v+1,0))/(8*v)
        keep=np.ones(len(N),bool)
        for i in range(0,len(N),256):
            keep[i:i+256]=((N[i:i+256]@B.T)<=room+1e-3).all(1)
        N=N[keep]; sets=[s for s,x in zip(sets,keep) if x]
        if not sets: return []
    # floating filter, exact test later on the new graphs
    return sets
def grow(lvl,cn,v,need):
    nx=set()
    for z in lvl:
        c,adj=z;k=len(c)
        for s in ext(z,cn,v,need):
            w=canon([x|((1<<k) if s>>i&1 else 0) for i,x in enumerate(adj)]+[s],list(c)+[cn])
            if w in nx: continue
            if psd(mat(w[1],w[0],v)): nx.add(w)
    return nx
if __name__=="__main__":
    mode=sys.argv[1]; v=int(sys.argv[2]); t0=time.time()
    if mode=="A":
        lvl={canon([0],[1])}; out=[]
        while lvl:
            out+=lvl; print("A",len(next(iter(lvl))[0]),len(lvl),round(time.time()-t0,1),flush=True); lvl=grow(lvl,1,v,True)
        open("GA%d.txt"%v,"w").write(repr(out)); print("complete",len(out))
    else:
        job,jobs=int(sys.argv[3]),int(sys.argv[4]); L=eval(open("GA%d.txt"%v).read()); L=sorted(L,key=lambda z:(len(z[0]),z))[job::jobs]
        f=open("GB%d_%d.txt"%(v,job),"w"); tot=0
        for z in L:
            lvl={z}; cnt=[]
            while lvl:
                cnt.append(len(lvl)); tot+=len(lvl)
                for w in lvl: f.write(repr(w)+"\n")
                lvl=grow(lvl,-1,v,False)
            print(len(z[0]),cnt,round(time.time()-t0,1),flush=True)
        print("complete",tot,flush=True)
