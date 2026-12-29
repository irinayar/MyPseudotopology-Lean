# usage: run.py n delta threads timelimit maxstates
import ctypes,sys,time,numpy as np
from concurrent.futures import ThreadPoolExecutor
n,d,TH=map(int,sys.argv[1:4]); TL=float(sys.argv[4]); MX=int(sys.argv[5]); a,b=n//2+d,n//2-d; ta,tb=-((5+d)//2),-((5-d)//2)
lib=ctypes.CDLL("./ex.dll"); lib.expand.restype=ctypes.c_longlong; K=64; t0=time.time()
def job(S):
    cap=max(20000,60*len(S))
    while True:
        out=np.empty((cap,K),np.uint8); full=np.empty((len(S),K),np.uint8); st=np.zeros(4,np.int64); S=np.ascontiguousarray(S)
        r=lib.expand(S.ctypes.data_as(ctypes.c_void_p),ctypes.c_longlong(len(S)),out.ctypes.data_as(ctypes.c_void_p),ctypes.c_longlong(cap),n,a,b,ta,tb,full.ctypes.data_as(ctypes.c_void_p),st.ctypes.data_as(ctypes.c_void_p))
        if r==-1: cap*=4; continue
        assert r>=0,("too many vectors",r); return uniq(out[:r]),full[:st[0]].copy(),st
def uniq(A):
    if not len(A): return A.reshape(0,K).copy()
    v=np.ascontiguousarray(A).view([("",np.uint64)]*8).ravel(); return np.unique(v).view(np.uint8).reshape(-1,K)
S=np.zeros((a,K),np.uint8); S[:,0]=128+np.arange(1,a+1); fu=[]; lv=1
while len(S):
    L=min(2000,max(1,len(S)//(4*TH)+1)); rng=np.random.default_rng(0); S=S[rng.permutation(len(S))]; parts=[S[i:i+L] for i in range(0,len(S),L)]; new=[]; tot=np.zeros(4,np.int64)
    with ThreadPoolExecutor(TH) as ex:
        for o,f,st in ex.map(job,parts):
            new.append(o); tot+=st
            if len(f): fu.append(f)
            if sum(map(len,new))>4*MX: new=[uniq(np.concatenate(new))]
            if time.time()-t0>TL: print("TIMEOUT at blocks",lv,"states",len(S),flush=True); import os; os._exit(1)
    print("d",d,"blocks",lv,"states",len(S),"lp-pruned",tot[1],"complete",tot[0],round(time.time()-t0,1),flush=True)
    S=uniq(np.concatenate(new)); lv+=1
    if len(S)>MX: print("TOO MANY",len(S)); sys.exit(1)
F=uniq(np.concatenate(fu)) if fu else np.zeros((0,K),np.uint8); np.save(f"full_{n}_{d}.npy",F); print("STRUCTURES n",n,"a",a,"b",b,":",len(F),round(time.time()-t0,1),"s")
