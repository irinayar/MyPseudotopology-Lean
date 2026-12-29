# all.py n target gmin gmax Kmax seconds workers : every faithful action (from the list of groups) with every sign character, no sampling
import sys
if len(sys.argv)==8:      # in the main process only; the workers see the shortened list
    n,target,gmin,gmax,KM,tot,w=map(int,sys.argv[1:8])
    sys.argv=["sym.py",str(n),str(target),str(tot),str(w),str(KM),"12"]
import importlib.util,time,json
from collections import Counter
sp=importlib.util.spec_from_file_location("sym","sym.py"); sym=importlib.util.module_from_spec(sp); sys.modules["sym"]=sym; sp.loader.exec_module(sym)
def jobs():
    out=[]; seen=set()
    for name,gens in sym.groups():
        if len(gens[0])>n: continue
        o=len(sym.closure(gens))
        if not gmin<=o<=gmax: continue
        G,acts,sg=sym.actions(gens,n); deg=[len(a[0]) for a in acts]
        for m in sym.multisets(deg,n):
            if sum(deg[i]==1 for i in m)>n//2: continue
            P=[]
            for j in range(len(G)):
                p=[]
                for i in m: q=len(p); p+=[q+x for x in acts[i][j]]
                P.append(tuple(p))
            if len(set(P))<len(G): continue
            for s in sg:
                # one representative up to equal multiset of (cycle type, sign) data would lose cases, so keep all
                key=tuple(sorted(zip(P,s)))
                if key in seen: continue
                seen.add(key); out.append((name,m,[deg[i] for i in m],P,s,target,12))
    return out
if __name__=="__main__":
    from multiprocessing import Pool
    import random
    t0=time.time(); J=jobs(); random.Random(2).shuffle(J); J.sort(key=lambda j:-len(j[3])); print(n,"target",target,"jobs",len(J),round(time.time()-t0,1),flush=True); C=Counter(); bad=Counter()
    with Pool(w,initializer=sym.init,initargs=(n,)) as pool, open(f"all{n}_{target}_{gmin}.txt","w") as f:
        for r in pool.imap_unordered(sym.run,J):
            C[r[4]]+=1; f.write(json.dumps(r[:6])+"\n")
            if r[4] in("time","skip") : bad[r[0]]+=r[3]>0
            if r[4]=="FOUND": print("FOUND",r[:6],flush=True); json.dump(r,open(f"allfound{n}_{r[5]}.json","w"))
            if time.time()-t0>tot: print("stopped"); pool.terminate(); break
    print(n,target,dict(C),"undecided",dict(bad),round(time.time()-t0))
