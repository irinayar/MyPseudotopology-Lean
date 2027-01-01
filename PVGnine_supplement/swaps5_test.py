# Test of swaps5_supports.c and swaps5_signs.c with the known laws with 30 classes on 18 sites that have a symmetry which exchanges exactly c = 6 or 8 pairs of sites.
#   python swaps5_test.py 6        python swaps5_test.py 8
# The lists of types come from swaps4.py and laws30.py.  The supports program must keep every beginning of the numbers of orbits (for c=8 the beginnings that end with a support that occurs, and every 16th).
# The signs program must find the signs.  Compile the second version of swaps5_supports.c first (see there).
import sys,os,itertools,ctypes as ct,time
if not __debug__: raise SystemExit('do not use python -O: the checks would be skipped')
HERE=os.path.dirname(os.path.abspath(__file__)); EXT='.dll' if os.name=='nt' else '.so'
c=int(sys.argv[1]); import swaps4 as W
SUP=[t for z in range(c,0,-1) for t in itertools.combinations(range(c),z)]; n=len(SUP); ix={t:i for i,t in enumerate(SUP)}
PM=[[ix[tuple(sorted(p[i] for i in t))] for t in SUP] for p in itertools.permutations(range(c))] if c<8 else [list(range(n))]
fl=(ct.c_int*(n*len(PM)))(*[x for r in PM for x in r]); S=(ct.c_int*n)(*[sum(1<<i for i in t) for t in SUP])
D=ct.CDLL(os.path.join(HERE,'swaps5_supports_big'+EXT)); D.supports.restype=ct.c_longlong; CAP=20000; o=(ct.c_byte*(CAP*n))()
G=ct.CDLL(os.path.join(HERE,'swaps5_signs'+EXT)); G.signs.restype=ct.c_longlong
K=W.known(c); print('pairs',c,'known lists of types',len(K)); seen=set()
pos=lambda s:max(s,tuple(-a for a in s))
for O in K:
    v=[0]*n
    for s in O: v[ix[tuple(i for i in range(c) if s[i])]]+=1
    v=tuple(max(tuple(v[p[i]] for i in range(n)) for p in PM)); t0=time.time(); bad=0
    if v not in seen:
        seen.add(v); last=max(i for i in range(n) if v[i])
        qs=[q for q in range(n) if v[q] or q%(1 if c<8 else 16)==0]
        for q in qs:
            st=(ct.c_longlong*3)(); r=D.supports(c,n,S,fl,len(PM),(ct.c_int*n)(*(list(v[:q])+[0]*(n-q))),q,q+1,6000,10,o,ct.c_longlong(CAP),st); assert not st[1] and r<=CAP
            B=ct.string_at(o,r*n); bad+=v[:q+1] not in {tuple(B[i*n:i*n+q+1]) for i in range(r)}
        print('list with',sum(v),'orbits: tested beginnings',len(qs),'lost',bad,'seconds',round(time.time()-t0),flush=True)
    # signs: the columns in the order of the supports of v; compare up to the names of the pairs and the signs
    L=sorted(O,key=lambda s:(-sum(map(abs,s)),tuple(i for i in range(c) if s[i]))); k=len(L); cap=200000; u=(ct.c_int*(cap*c*k))(); st=(ct.c_longlong*3)()
    r=G.signs(c,k,(ct.c_int*k)(*[sum(1<<i for i in range(c) if s[i]) for s in L]),ct.c_longlong(3*10**7),u,ct.c_longlong(cap*c*k),st)
    T=set()
    for q in range(min(r,cap)): T.add(tuple(sorted(pos(tuple(u[(q*c+a)*k+j] for a in range(c))) for j in range(k))))
    hit=any(tuple(sorted(pos(tuple(a*b for a,b in zip(s,(1,)+e))) for s in L)) in T for e in itertools.product((1,-1),repeat=c-1))
    print('  signs: tables',r,'stopped',st[2],'the known one is found',hit,flush=True)
