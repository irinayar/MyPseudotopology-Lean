# finish the list: from the graphs with 16 blocks upwards (all of A already has at most 16 blocks; larger A are in GA file)
import sys,time; sys.path.insert(0,".")
from multiprocessing import Pool
from g6d import part,put
if __name__=="__main__":
    v=int(sys.argv[1]);w=int(sys.argv[2]);k0=int(sys.argv[3]);t0=time.time()
    A=defaultA={}
    big={}
    for z in eval(open("GA%d.txt"%v).read()):
        if len(z[0])>k0: big.setdefault(len(z[0]),[]).append((tuple(z[0]),tuple(z[1])))
    print("A graphs with more blocks",{k:len(x) for k,x in big.items()})
    cur=[z for z in (eval(l) for l in open("GD%d.txt"%v) if l.endswith("\n")) if len(z[0])==k0]; k=k0; out=open("GE%d.txt"%v,"w"); tot=0
    with Pool(w) as p:
        while cur or any(q>k for q in big):
            print("blocks",k,"graphs",len(cur),round(time.time()-t0,1),flush=True); d={}
            for i,s in enumerate(p.imap_unordered(part,[(z,-1,v,False) for z in cur],chunksize=1)):
                for g in s: put(d,g)
                if k>16: print("   ",i,len(s),round(time.time()-t0,1),flush=True)
            k+=1; cur=[g for l in d.values() for g,_ in l]
            for g in big.get(k,[]):
                put(d,g)
            cur=[g for l in d.values() for g,_ in l]; tot+=len(cur); out.write("".join(repr(x)+"\n" for x in cur)); out.flush()
    print("complete",tot,round(time.time()-t0,1),flush=True)
