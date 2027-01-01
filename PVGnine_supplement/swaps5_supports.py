# Laws with exactly 30 classes on 18 sites and a symmetry sigma that exchanges exactly c pairs of sites: the numbers of orbits for every support.
#   python swaps5_supports.py 5 PROCESSES     writes swaps5_supports_5.json (about half an hour with 13 processes)
#   python swaps5_supports.py 4 PROCESSES     test for four pairs (also with 3): swaps5_signs.py must then find all lists of swaps4_lists_4.json
# Compile swaps5_supports.c first (see there).  The supports are decided in the order of SUP, greatest sets first; the numbers of lists after some of the supports are printed.
import sys,os,json,itertools,time,ctypes as ct
if not __debug__: raise SystemExit('do not use python -O: the checks would be skipped')
from multiprocessing import Pool
HERE=os.path.dirname(os.path.abspath(__file__)); c=int(sys.argv[1]); CAP=200000
SUP=[t for z in range(c,0,-1) for t in itertools.combinations(range(c),z)]; n=len(SUP); ix={t:i for i,t in enumerate(SUP)}
NAMES=[ix[tuple(sorted(p[i] for i in t))] for p in itertools.permutations(range(c)) for t in SUP]
STOPS={3:[7],4:[5,10,15],5:[6,10,14,16,18,20,22,24,26,28,31]}[c]; D=None
def go(a):
    "all continuations of the list b up to the support number stop"
    global D,out
    b,stop=a
    if D is None: D=ct.CDLL(os.path.join(HERE,'swaps5_supports.dll' if os.name=='nt' else 'swaps5_supports.so')); D.supports.restype=ct.c_longlong; out=(ct.c_byte*(CAP*n))()
    st=(ct.c_longlong*3)()
    r=D.supports(c,n,(ct.c_int*n)(*[sum(1<<i for i in t) for t in SUP]),(ct.c_int*len(NAMES))(*NAMES),len(NAMES)//n,(ct.c_int*n)(*(list(b)+[0]*(n-len(b)))),len(b),stop,6000,10,out,ct.c_longlong(CAP),st)
    assert r<=CAP and not st[1]; B=ct.string_at(out,r*n); return [tuple(B[i*n:i*n+stop]) for i in range(r)],st[0]
if __name__=='__main__':
    t0=time.time(); L=[()]
    with Pool(int(sys.argv[2])) as P:
        for s in STOPS:
            R=[]; tests=0
            for r,k in P.imap_unordered(go,[(b,s) for b in L],chunksize=8): R+=r; tests+=k
            L=sorted(R); print('supports',s,'lists',len(L),'tests',tests,'seconds',round(time.time()-t0),flush=True)
    print('numbers of orbits',{k:sum(sum(a)==k for a in L) for k in range(16) if any(sum(a)==k for a in L)})
    json.dump([' '.join(map(str,a)) for a in L],open(f'swaps5_supports_{c}.json','w'),indent=0)
