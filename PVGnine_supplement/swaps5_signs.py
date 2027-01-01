# Laws with exactly 30 classes on 18 sites and a symmetry sigma that exchanges exactly c pairs of sites: the lists of types for the supports of swaps5_supports_c.json.
#   python swaps5_signs.py 5 PROCESSES     writes swaps4_lists_5.json; continue with  python swaps4.py 5 PROCESSES
#   python swaps5_signs.py 4 PROCESSES     test (also with 3): compares with swaps4_lists_4.json and writes swaps5_lists_4.json
# Compile swaps5_signs.c first (see there).  The lists are written up to the names of the pairs and the exchange of the two sites of a pair.
import sys,os,json,itertools,time,ctypes as ct,numpy as np
if not __debug__: raise SystemExit('do not use python -O: the checks would be skipped')
from multiprocessing import Pool
HERE=os.path.dirname(os.path.abspath(__file__)); c=int(sys.argv[1]); CAP=100000
pos=lambda s:max(s,tuple(-a for a in s))
T=sorted({pos(s) for s in itertools.product((0,1,-1),repeat=c) if any(s)},key=lambda s:(-sum(map(abs,s)),s)); ix={t:i for i,t in enumerate(T)}
SUP=[t for z in range(c,0,-1) for t in itertools.combinations(range(c),z)]
SYM=np.array(sorted({tuple(ix[pos(tuple(g*s[q] for g,q in zip((1,)+e,p)))] for s in T) for p in itertools.permutations(range(c)) for e in itertools.product((1,-1),repeat=c-1)}),dtype=np.int16)
def canon(l): X=np.sort(SYM[:,l],axis=1); return tuple(int(a) for a in X[np.lexsort(X.T[::-1])[0]])
D=None
def one(v):
    global D,out
    if D is None: D=ct.CDLL(os.path.join(HERE,'swaps5_signs.dll' if os.name=='nt' else 'swaps5_signs.so')); D.signs.restype=ct.c_longlong; out=(ct.c_int*(CAP*c*15))()
    S=[sum(1<<i for i in t) for t,a in zip(SUP,v) for _ in range(a)]; k=len(S); st=(ct.c_longlong*3)()
    r=D.signs(c,k,(ct.c_int*k)(*S),ct.c_longlong(10**12),out,ct.c_longlong(CAP*c*k),st); assert r<=CAP and not st[2]
    return {canon([ix[pos(tuple(out[(q*c+a)*k+j] for a in range(c)))] for j in range(k)]) for q in range(r)},r,st[0]
if __name__=='__main__':
    L=[tuple(map(int,a.split())) for a in json.load(open(f'swaps5_supports_{c}.json'))]; t0=time.time(); R=set(); tables=nodes=w=0
    with Pool(int(sys.argv[2])) as P:
        for a,r,q in P.imap_unordered(one,L,chunksize=16): R|=a; tables+=r; nodes+=q; w+=r>0
    print('lists of supports',len(L),'with signs',w,'tables of signs',tables,'tests',nodes,'lists of types up to names',len(R),'seconds',round(time.time()-t0))
    print('numbers of orbits',{k:sum(len(a)==k for a in R) for k in range(16) if any(len(a)==k for a in R)})
    J=[[''.join('0+-'[a] for a in T[i]) for i in l] for l in sorted(R)]; json.dump(J,open(f'swaps{5 if c<5 else 4}_lists_{c}.json','w'),indent=0)
    if c<5:
        K={canon([ix[pos(tuple('0+-'.index(x) if x!='-' else -1 for x in s))] for s in O]) for O in json.load(open(f'swaps4_lists_{c}.json'))}; print(f'lists of swaps4_lists_{c}.json',len(K),'of them found',len(R&K))
