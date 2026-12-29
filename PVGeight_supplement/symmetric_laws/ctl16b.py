import sys,json,time
sys.argv=["sym.py","16","26","60","8","20000","50"]
import importlib.util
sp=importlib.util.spec_from_file_location("sym","sym.py"); sym=importlib.util.module_from_spec(sp); sys.modules["sym"]=sym; sp.loader.exec_module(sym)
D=json.load(open("ctl16.json")); G=[(tuple(p),s) for p,s in zip(D["P"],D["s"])]
def mu(a,b): return (tuple(a[0][i] for i in b[0]),a[1]*b[1])
def clo(g):
    e=(tuple(range(16)),1); S={e}; fr=[e]
    while fr:
        nx=[]
        for a in fr:
            for h in g:
                b=mu(a,h)
                if b not in S: S.add(b); nx.append(b)
        fr=nx
    return frozenset(S)
def orbs(H):
    seen=set(); o=[]
    for i in range(16):
        if i in seen: continue
        c={p[i] for p,s in H}; seen|=c; o.append(len(c))
    return sorted(o)
if __name__=="__main__":
    import numpy as np
    from multiprocessing import Pool
    subs={clo([a,b]) for a in G for b in G}; subs=[H for H in subs if len(H)>=3]
    jobs=[]
    for H in subs:
        L=sorted(H)
        for t in (26,25): jobs.append((f"order{len(L)}",None,orbs(H),[p for p,s in L],[s for p,s in L],t,50))
    jobs.sort(key=lambda j:-len(j[3])); print("jobs",len(jobs))
    t0=time.time()
    with Pool(10,initializer=sym.init,initargs=(16,)) as pool:
        it=pool.imap(sym.run,jobs)
        for j in jobs:
            try: r=it.next(timeout=max(1,62-(time.time()-t0)))
            except Exception as e: print("not finished",j[0],j[2],j[5],type(e).__name__); continue
            print(j[0],j[2],"signs",sum(s<0 for s in j[4]),"target",j[5],"K",r[3],r[4],r[5],round(time.time()-t0),flush=True)
        pool.terminate()
