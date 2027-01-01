# python four30_sets.py PROCESSES F LO HI [SECONDS] : four cycles, the F fixed classes are chosen (one set for each orbit of the symmetry group), LO<=m<=HI
import sys,time,ctypes as ct,json,os
from multiprocessing import Pool
W=16
def job(a):
    k,lo,hi,z,t,X,tw,p=a; D=ct.CDLL(os.path.abspath('four30.dll')); D.run.restype=ct.c_longlong
    ty=sum(([i]*x for i,x in zip((1,2,3,0),t)),[]); C=20000; o=(ct.c_int*(7*k*C))(); st=(ct.c_longlong*15)(); f=len(X)
    u=time.time(); n=D.run(k,(ct.c_int*k)(*ty),lo,hi,f,(ct.c_int*(8*f))(*sum(X,())),(ct.c_int*7)(*tw),p,W,o,ct.c_longlong(7*k*C),st); assert n<=C
    return (z,t),[[list(o[(r*7+j)*k:(r*7+j+1)*k]) for j in range(7)] for r in range(n)],list(st),time.time()-u
if __name__=='__main__':
    from four30_orbits import orbits
    N,f,lo,hi=map(int,sys.argv[1:5]); k=10-f//3; E=time.time()+float(sys.argv[5]) if len(sys.argv)>5 else time.time()+1e6
    O=orbits(f); L=[]
    for z,(X,g,tw,_) in enumerate(O):
        for a in range(1,k):
            for b in range(1,k-a):
                for c in range(1,k-a-b+1):
                    if g[0] and a<b or g[1] and b<c: continue
                    L+=[(k,lo,hi,z,(a,b,c,k-a-b-c),X,tw,p) for p in range(W)]
    print(len(O),'sets',len(L),'jobs',flush=True); R={}; S={}; Z={}; C={}; done=0; q=Pool(N); it=q.imap_unordered(job,L); H={}
    for l in L: H[l[3]]=H.get(l[3],0)+1
    try:
        for _ in L:
            a,s,st,u=it.next(max(.01,E-time.time())); K=a[0]; done+=1
            if s: R.setdefault(str(a),[]).extend(s)
            Z[K]=Z.get(K,0)+u; C[K]=C.get(K,0)+1; S[K]=x=[u+v for u,v in zip(S.get(K,[0]*15),st)]
            if C[K]==H[K]: print(K,O[K][0],'rows',[(x[2*i]//(W if i<2 else 1),x[2*i+1]//(W if i<2 else 1)) for i in range(7)],'certificates',x[14],'left',sum(len(v) for a,v in R.items() if eval(a)[0]==K),f'{Z[K]:.0f} s',flush=True)
        json.dump([[O[z][0] for z in range(len(O))],R],open(f'four30_sets.json','w')); print('left in all',sum(map(len,R.values())))
    except Exception as e:
        print('stopped',type(e).__name__,done,'of',len(L),{K:(C[K],H[K],round(Z[K])) for K in C if C[K]<H[K]}); q.terminate()
