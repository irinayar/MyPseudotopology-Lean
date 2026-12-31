# python five30.py PROCESSES [f ...] : laws with 30 classes on 18 sites and a symmetry of order 3 with five cycles; f = number of fixed classes (0 3 6 9)
# writes the tables that are left to five30_f.json; then run five30_exact.py on these files
import sys,time,ctypes as ct,itertools as I,json,os
from multiprocessing import Pool
def graphs(f):                       # graphs with f edges on five points, one for each isomorphism class, with many exchangeable neighbours
    P=list(I.combinations(range(5),2)); best={}
    for g in I.combinations(P,f):
        G=set(g); key=min(tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in g)) for p in I.permutations(range(5)))
        tw=[0]+[int({tuple(sorted(({j-1:j,j:j-1}.get(a,a),{j-1:j,j:j-1}.get(b,b)))) for a,b in g}==G) for j in range(1,5)]
        if key not in best or sum(tw)>sum(best[key][1]): best[key]=(g,tw)
    return list(best.values())
def types(k): return [(a,b,c,k-a-b-c) for a in range(2,k) for b in range(2,a+1) for c in range(2,b+1) if a+b+c<=k]
def job(a):
    k,t,g,tw,p,ps=a; D=ct.CDLL(os.path.abspath('five30.dll')); D.run.restype=ct.c_longlong; f=30-3*k
    ty=sum(([i]*x for i,x in zip((1,2,3,0),t)),[]); cap=5*k*200000; o=(ct.c_int*cap)(); st=(ct.c_longlong*11)()
    z=time.time(); n=D.run(k,(ct.c_int*k)(*ty),f,(ct.c_int*(2*f+1))(*sum(g,())),(ct.c_int*5)(*tw),p,ps,o,ct.c_longlong(cap),st); assert n<=200000
    return a,[[list(o[r*5*k+j*k:r*5*k+j*k+k]) for j in range(5)] for r in range(n)],list(st),time.time()-z
if __name__=='__main__':
    N=int(sys.argv[1]); F=list(map(int,sys.argv[2:])) or [0,3,6,9]; L=[]
    for f in F:
        k=(30-f)//3
        for t in types(k):
            for g,tw in graphs(f): L+=[(k,t,g,tw,p,24) for p in range(24)]
    print(len(L),'jobs',flush=True); R={}; S={}; T={}; C={}
    with Pool(N) as q:
        for a,s,st,z in q.imap_unordered(job,L):
            key=a[:3]; R.setdefault(key,[]).extend(s); T[key]=T.get(key,0)+z; C[key]=C.get(key,0)+1; S[key]=x=[u+v for u,v in zip(S.get(key,[0]*11),st)]
            if C[key]==24: print(key,'rows',[(x[2*i]//(24 if i<2 else 1),x[2*i+1]//(24 if i<2 else 1)) for i in range(5)],'certificates',x[10],'left',len(R[key]),f'{T[key]:.0f} s',flush=True)
    json.dump([[k,sorted(v)] for k,v in sorted(R.items())],open('five30_%s.json'%'_'.join(map(str,F)),'w')); print('left in all',sum(map(len,R.values())))
