"""Does twelve.c lose solutions?  There are none for the true conditions, so the right sides of (d) and (e) are multiplied here by h = 2 or 3.
Then some sets of twelve columns are allowed.  For 23 given sets the search runs over a short list of columns that contains the given ones.
1. The lists of solutions with and without the test with the vector y are compared.
2. A separate program (cutting planes, local search for the integers b_l, k) looks for a contradiction for each given set.
Two sets are the same if a permutation of rows of equal type carries one to the other, because the search treats only one set from each class.
  python twelve_planted.py 12         the argument is the number of processes; about two minutes; compile twelve.c first"""
import numpy as np,ctypes as ct,itertools,os,sys
from collections import Counter
from multiprocessing import Pool
from scipy.optimize import linprog
SETS=[([0,0,13,13,14,14,16,16,23,23,27,27],[[477,935,3467,1395,1395,2518,3223,1749,1615,2793,2794,2794]]),([0,0,7,11,13,14,16,16,23,27,29,30],[[351,687,749,749,1269,1990,3491,3491,2522,2522,3667,3667],[351,687,749,749,1269,1990,3491,3427,2899,3290,3290,2963],[351,687,749,749,1269,3286,3018,3290,3491,3491,1875,2899],[351,687,749,749,1270,1990,3667,3667,3491,3491,2521,2522],[351,687,749,749,1270,1990,2963,2963,3427,3427,3289,3290],[351,687,749,749,1270,3286,3018,3289,3491,3427,1875,2963],[351,687,749,749,1270,3285,3018,3290,3491,3491,1875,2899],[351,687,749,749,1270,3285,3018,3290,3427,3427,1939,2963],[351,687,749,749,1270,3013,3290,3290,3427,1875,2963,3491],[351,687,749,749,1765,3403,3290,1939,2899,3286,2546,3491],[351,687,749,749,1765,3290,3290,3399,2963,2963,1522,3427],[351,687,749,749,1765,3290,3290,3399,2963,1939,2546,3427],[351,687,749,749,1766,3399,1875,2963,3290,3491,3289,2546],[351,687,749,749,1766,3399,1939,2899,3290,3290,2545,3491],[351,687,749,749,1766,3399,2963,2963,1522,3427,3289,3290],[351,687,749,749,1766,3286,2963,2963,1522,3289,3403,3427],[351,687,749,749,1766,3286,2963,2899,3290,3403,1521,3491],[351,687,749,749,1766,3286,2963,1875,3491,3403,3290,2545],[351,687,749,749,1766,3286,2963,1875,3467,3427,3289,2546],[351,687,749,749,1766,3286,2963,1939,3427,3403,3290,2545],[351,687,749,749,1766,3286,2899,2899,1522,3289,3467,3491],[351,687,749,749,1766,3286,2899,1875,3491,3467,3290,2545]])]
def canon(o,ty):
    B=np.array([[T>>x&1 for T in o] for x in range(12)]); cl=[np.nonzero(np.array(ty)==t)[0] for t in np.unique(ty)]
    # canonical form of the 12x12 table under column permutations and permutations inside the classes: complete search over the classes
    best=None
    for ps in itertools.product(*[list(itertools.permutations(c)) for c in cl]):
        p=[x for q in ps for x in q]; W=B[p]; k=tuple(sorted(map(tuple,W.T.tolist())))
        if best is None or k<best: best=k
    return best
def test(a):
    o,ty,h=a; g=np.array([t>>4 for t in ty]); K=[[t>>r&1 for t in ty] for r in range(4)]; C=[[T>>x&1 for x in range(12)] for T in o]; D=np.array([[0]*12]*2+K+C); B=D^(1-g); X=2*B-1
    Ae=[g==0,g==1]+[np.array(k) for k in K]+[np.array(c) for c in C]; be=[40,40]+[45]*16; A=[];b=[]; G=X.T@X
    for x in range(12):
        A.append((G[x]**2-4)//32); b.append(80*h)
        for y in range(x):
            if G[x,y]!=-18: r=np.zeros(12); r[x]=r[y]=5+(G[x,y]+2)//4; A.append(r); b.append(90*h)
    rng=np.random.default_rng(1); n=18
    for it in range(400):
        L=linprog(rng.normal(size=12),A_ub=np.array(A,float),b_ub=b,A_eq=np.array(Ae,float),b_eq=be,bounds=(0,8))
        if L.status==2: return 'contradiction',it
        if L.status!=0: return 'lp',it
        v=L.x; new=0
        # value of (b,k): homogeneous matrix form in z=(b,k) plus linear part
        BB=np.c_[B.T,-np.ones(12)]; M=np.zeros((19,19)); M[:18,:18]=40+45*np.eye(18); M[:18,18]=M[18,:18]=-85; M[18,18]=170; q=np.r_[-85*np.ones(18),170.]
        M=h*M-BB.T@(v[:,None]*BB); q=h*q+BB.T@v
        for st in range(60):
            z=rng.integers(-1,2,19) if st%2 else rng.integers(-1,2,19)*(rng.random(19)<.3)
            val=z@M@z+q@z
            while 1:
                gr=2*M@z+q; d=np.diag(M); up=d+gr; dn=d-gr; pu=np.add.outer(up,up)+2*M; pm=np.add.outer(up,dn)-2*M; pd=np.add.outer(dn,dn)+2*M
                for Q_ in (pu,pd): np.fill_diagonal(Q_,9e9)
                np.fill_diagonal(pm,9e9); c=[up.min(),dn.min(),pu.min(),pm.min(),pd.min()]; w=int(np.argmin(c))
                if c[w]>-1e-7: break
                if w==0: z[up.argmin()]+=1
                elif w==1: z[dn.argmin()]-=1
                else:
                    i,j=np.unravel_index((pu,pm,pd)[w-2].argmin(),(19,19)); z[i]+=1 if w<4 else -1; z[j]+=1 if w==2 else -1
                val+=c[w]
                if abs(z).max()>50: break
            if z@M@z+q@z<-1e-5:
                zb=z[:18]; k=int(z[18]); F=zb@B-k; s=int(zb.sum()); A.append(F*(F-1)); b.append(h*(40*s*s+45*int((zb**2).sum())-85*(2*k+1)*s+170*k*(k+1))); new+=1
        if not new and it>20: return 'no contradiction found',it
    return 'open',it
def f(z):
    o,ty,k=z; ty=np.array(ty,np.int32); D=ct.CDLL(os.path.abspath('twelve.dll')); D.tune(0,2); D.run.argtypes=[ct.c_void_p,ct.c_longlong,ct.c_int,ct.c_longlong,ct.c_void_p,ct.c_void_p]; D.control.argtypes=[ct.c_int,ct.c_void_p]
    g=np.random.default_rng(k); S=[T for T in range(4096) if bin(T).count('1')==7]; key=lambda T: tuple(sorted((int(t),T>>x&1) for x,t in enumerate(ty)))
    ks={key(int(T)) for T in o}|{key(int(T)) for T in g.choice(S,k%4)}; al=np.zeros(4096,np.uint8); al[[T for T in S if key(T) in ks]]=1; res=[]; co=canon(o,ty)
    for h in (2,3):
        for hon in (0,3):
            D.hon(hon); D.control(h,al.ctypes.data); I=np.zeros(32,np.int64); O=np.zeros((64,12),np.int32); r=D.run(ty.ctypes.data,4000,30,3000,I.ctypes.data,O.ctypes.data)
            if 0<=r<=64: res.append((h,hon,frozenset(canon(q,ty) for q in O[:r].tolist()),co))
    return z,res
if __name__=='__main__':
    J=[(o,t,k) for t,O in SETS for o in O for k in range(8)]; same=n=0; W={}
    with Pool(int(sys.argv[1])) as p:
        for z,q in p.imap(f,J):
            d={}
            for h,hon,s,co in q: d[h,hon]=s; W.setdefault((tuple(z[0]),tuple(z[1]),h),set()).add(co in s)
            for h in (2,3):
                if (h,0) in d and (h,3) in d: n+=1; same+=d[h,0]==d[h,3]
        ks=list(W); r=p.map(test,ks,chunksize=1)
    print('pairs of finished runs',n,' equal lists of solutions with and without the vectors y',same)
    for k,v in sorted(Counter((x[0],'found by the search' if W[a]=={True} else 'not found by the search' if W[a]=={False} else 'DIFFERENT') for a,x in zip(ks,r)).items()): print(k,v)
