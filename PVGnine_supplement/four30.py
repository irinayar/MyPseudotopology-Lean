# python four30.py PROCESSES K [SECONDS] : see four30.c; K = number of moving orbits (7 to 10); stops after SECONDS
import sys,time,ctypes as ct,json,os
from multiprocessing import Pool
H={7:(24,35),8:(12,35),9:(0,24),10:(0,0)}; W=48
def types(k): return [(a,b,c,k-a-b-c) for a in range(1,k) for b in range(1,a+1) for c in range(1,b+1) if a+b+c<=k]
def job(a):
    k,t,p=a; D=ct.CDLL(os.path.abspath('four30.dll')); D.run.restype=ct.c_longlong
    ty=sum(([i]*x for i,x in zip((1,2,3,0),t)),[]); C=100000; o=(ct.c_int*(7*k*C))(); st=(ct.c_longlong*15)()
    z=time.time(); n=D.run(k,(ct.c_int*k)(*ty),*H[k],0,(ct.c_int*1)(),(ct.c_int*7)(0,1,1,1,0,1,1),p,W,o,ct.c_longlong(7*k*C),st); assert n<=C
    return a,[[list(o[(r*7+j)*k:(r*7+j+1)*k]) for j in range(7)] for r in range(n)],list(st),time.time()-z
if __name__=='__main__':
    N=int(sys.argv[1]); k=int(sys.argv[2]); E=time.time()+float(sys.argv[3]) if len(sys.argv)>3 else time.time()+1e6
    L=[(k,t,p) for t in types(k) for p in range(W)]; R={}; S={}; Z={}; C={}
    print(len(L),'jobs',flush=True); q=Pool(N); it=q.imap_unordered(job,L)
    try:
        for _ in L:
            a,s,st,z=it.next(max(.01,E-time.time())); K=a[1]; R.setdefault(K,[]).extend(s); Z[K]=Z.get(K,0)+z; C[K]=C.get(K,0)+1; S[K]=x=[u+v for u,v in zip(S.get(K,[0]*15),st)]
            if C[K]==W: print(K,'rows',[(x[2*i]//(W if i<2 else 1),x[2*i+1]//(W if i<2 else 1)) for i in range(7)],'certificates',x[14],'left',len(R[K]),f'{Z[K]:.0f} s',flush=True)
        json.dump([[K,sorted(v)] for K,v in sorted(R.items())],open(f'four30_{k}.json','w')); print('left in all',sum(map(len,R.values())))
    except Exception as e:
        print('stopped',type(e).__name__,{K:(C[K],Z[K],S[K][:14]) for K in C if C[K]<W}); q.terminate()
