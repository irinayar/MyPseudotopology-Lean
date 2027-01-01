# python six30.py PROCESSES K [SECONDS] : see six30.c; K = number of moving orbits (7 to 10)
import sys,time,ctypes as ct,json,os
from multiprocessing import Pool
from six30_supports import reps
H={7:(0,35),8:(0,32),9:(0,20),10:(0,0)}; W=64; R=5   # bounds for the mass m of the fixed classes
def job(a):
    k,n,F,tw,fo,b,p=a; D=ct.CDLL(os.path.abspath('six30.dll')); D.run.restype=ct.c_longlong; I=lambda v:(ct.c_int*max(1,len(v)))(*v)
    ty=[1]*(k-b)+[3]*b; C=200000; o=(ct.c_int*(R*k*C))(); st=(ct.c_longlong*15)()
    gp=[sum((e[j+1]>0)<<j for j in range(R)) for e in F]
    z=time.time(); r=D.run(k,I(ty),*H[k],len(F),I(gp),I(tw),I(fo),p,W,o,ct.c_longlong(R*k*C),st); assert r<=C
    return a,[[ty]+[list(o[(q*R+j)*k:(q*R+j+1)*k]) for j in range(R)] for q in range(r)],list(st),time.time()-z
if __name__=='__main__':
    N=int(sys.argv[1]); k=int(sys.argv[2]); E=time.time()+(float(sys.argv[3]) if len(sys.argv)>3 else 1e6); L=[]
    for n,(F,tw,orb,st,size) in enumerate(reps(30-3*k)):
        print('set of fixed classes',n,F,flush=True)
        for b in range(k+1): L+=[(k,n,F,tw[1:6],[int(r in orb) for r in range(1,6)],b,p) for p in range(W)]
    T=[]; S={}; Z={}; C={}; q=Pool(N); it=q.imap_unordered(job,L)
    try:
        for _ in L:
            a,s,st,z=it.next(max(.01,E-time.time())); K=(a[1],a[5]); T+=[[a[2],x] for x in s]; Z[K]=Z.get(K,0)+z; C[K]=C.get(K,0)+1; S[K]=x=[u+v for u,v in zip(S.get(K,[0]*16),st+[len(s)])]
            if C[K]==W and x[2]: print('set',K[0],'orbits with sum 3 on the first cycle',K[1],'rows',[(x[2*i]//(W if i<2 else 1),x[2*i+1]//(W if i<2 else 1)) for i in range(R)],'certificates',x[14],'left',x[15],f'{Z[K]:.0f} s',flush=True)
        json.dump(sorted(T),open(f'six30_{k}.json','w')); print('left in all',len(T))
    except Exception as e:
        print('stopped',type(e).__name__,{K:(C[K],round(Z[K]),S[K]) for K in C if C[K]<W}); q.terminate()
