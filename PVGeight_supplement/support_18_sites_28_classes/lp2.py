# joint LP (bounds on q_x and the 28 used classes) for the structures that cone.py leaves
import sys,json,glob,time,numpy as np
pt,pts=int(sys.argv[1]),int(sys.argv[2]); sys.argv=["x","18","0","1","1"]
import lp as L
rest=sorted((d,i) for f in glob.glob("cone_18_*.json") for d,i,r in json.load(open(f))["rest"]); K={(d,i):k for d,i,k in L.items}; t0=time.time(); c={}; left=[]
for d,i in rest[pt::pts]:
    r=L.solve(*L.dec(K[d,i]))[0]; c[r]=c.get(r,0)+1
    if r!=0 and r!=1: left.append((d,i))
print("of",len(rest[pt::pts]),c,round(time.time()-t0,1),flush=True); json.dump(left,open(f"lp2_{pt}.json","w"))
