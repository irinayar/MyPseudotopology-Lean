"""Compares the completions of pairsearch.py and thirdpair.py with those of the second program pairsecond.c (python pairsecond.py processes)."""
import ctypes as C,os,pickle,sys,time,json,numpy as np
from multiprocessing import Pool
B=360*np.eye(18)-20; b=np.arange(2**18); BZ=b[np.array([bin(x).count('1')==9 for x in range(2**18)])].astype(np.uint32); ZZ=(BZ[:,None]>>np.arange(18).astype(np.uint32)&1).astype(float)*2-1; L=None
bits=lambda M:((np.asarray(M)==1).astype(np.int64)@(1<<np.arange(18))).astype(np.uint32); p=lambda v,t:v.ctypes.data_as(C.POINTER(t))
def f(a):                   # name, patterns, doubled weights, list of (l,m,nodes,completions), first step or not; all patterns orthogonal to the kernel are given to the C program, in the first step only those with z_0!=z_1 (for the third pair the sites are numbered in another way)
    global L
    if L is None: L=C.CDLL(os.path.abspath('pairsecond.dll'))
    k,K,w,o,e01=a; K=np.array(K,dtype=np.int64); w=np.array(w,dtype=np.int32); R=B-(K.T*w.astype(float))@K; Q=np.ascontiguousarray(np.linalg.pinv(R,rcond=1e-9,hermitian=True)); e,U=np.linalg.eigh(R); N=U[:,abs(e)<1e-6]
    Z=np.ascontiguousarray(BZ[(abs(ZZ@N)<1e-6).all(1)&((ZZ[:,0]!=ZZ[:,1])|(not e01))]); x=bits(K); buf=np.zeros(13*20000,np.int32); r=[0,0,0]; bad=[]
    for l,m,n,s in o:
        nd=C.c_longlong(); c=L.pairs(len(x),p(x,C.c_uint),p(w,C.c_int),p(Q,C.c_double),p(Z,C.c_uint),len(Z),l,m,p(buf,C.c_int),20000,C.byref(nd)); assert c>=0,c
        g=sorted(tuple(sorted(int(t) for t in q[1:1+q[0]])) for q in buf[:13*c].reshape(c,13)); h=sorted(tuple(sorted(int(t) for t in bits(Y)|(np.asarray(v)==15).astype(np.uint32)<<18)) for Y,v in s)
        r[0]+=1; r[1]+=c; r[2]+=len(s); bad+=[(k,l,m)] if g!=h or len(set(g))!=c else []
    return r,bad
if __name__=='__main__':
    import classes12 as cs; t0=time.time(); S=json.load(open('sets12.json')); J1=[(k,cs.pat(cs.A[S[k][0]],S[k][1]).tolist(),S[k][2],o,True) for k,o in pickle.load(open('second.pkl','rb'))]
    T=pickle.load(open('types2.pkl','rb')); D={}
    for j,l,m,n,s in pickle.load(open('third.pkl','rb')): D.setdefault(j,[]).append((l,m,n,s))
    J2=[(j,np.array(T[j])[:,1:].tolist(),np.array(T[j])[:,0].tolist(),o,False) for j,o in D.items()]
    with Pool(int(sys.argv[1])) as q:
        for nm,J in (('second pair',J1),('third pair',J2)):
            r=np.zeros(3,int); bad=[]
            for a,c in q.imap_unordered(f,J): r+=a; bad+=c
            print(nm+': given sets',len(J),'tests',r[0],'completions of the second program',r[1],'of the first',r[2],'tests with a difference',len(bad),bad[:3],'%.0f s'%(time.time()-t0),flush=True)
