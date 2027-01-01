# Laws with exactly 30 classes on 18 sites and a symmetry sigma that exchanges exactly c pairs of sites: the tables of signs.
#   python swaps4.py 4 PROCESSES            the lists of swaps4_lists_4.json; the result must be 0 tables
#   python swaps4.py 3 PROCESSES            control: three pairs, excluded in the article by another proof
#   python swaps4.py 6 PROCESSES known      control: c=6 or 8 with the lists of types of the known laws (laws30.py); the tables that are found must be laws
# Step 1: for every list all tables of the c rows of the pairs, up to the names of the pairs and the exchange of the two sites of a pair.
# Step 2: every table is continued by the 18-2c other sites.  Compile swaps4.c first (see there).  Every exclusion is proved with integers in swaps4.c.
import sys,json,itertools,time,os,ctypes as ct
if not __debug__: raise SystemExit('do not use python -O: the checks would be skipped')
from multiprocessing import Pool
HERE=os.path.dirname(os.path.abspath(__file__)); LIM=10**13
def lib():
    D=ct.CDLL(os.path.join(HERE,'swaps4.dll' if os.name=='nt' else 'swaps4.so')); D.tables.restype=D.extend.restype=ct.c_longlong; return D
ints=lambda v:(ct.c_int*len(v))(*v)
def parameters(c,O):
    k=len(O); f=30-2*k; return k,f,ints([x for s in O for x in s]),ints([O.index(s) for s in O]+[99]*f)
def can(s):
    for a in s:
        if a: return s if a>0 else tuple(-x for x in s)
    return s
def normal(c,O,t):
    "the least form of the table under the names of the pairs, the exchanges in the pairs, and the order and signs of the columns"
    cols=[(O[j] if j<len(O) else (0,)*c,tuple(t[a][j] for a in range(c))) for j in range(len(t[0]))]; best=None
    for p in itertools.permutations(range(c)):
        q=[(tuple(s[a] for a in p),can(tuple(v[a] for a in p))) for s,v in cols]
        for e in itertools.product((1,-1),repeat=c-1):
            z=sorted((can(tuple(a*b for a,b in zip(s,(1,)+e))),v) for s,v in q)
            if best is None or z<best: best=z
    return tuple(best)
def first(a):
    c,i,O,reduce=a; k,f,ty,kd=parameters(c,O); K=k+f; R=18-c; C=200000; o=(ct.c_int*(R*K*C))(); st=(ct.c_longlong*60)()
    r=lib().tables(c,k,f,ty,kd,ct.c_longlong(LIM),o,ct.c_longlong(R*K*C),st)
    if r>C or st[2*R+1]: raise RuntimeError('a list is full or the limit is reached')
    A=[tuple(tuple(o[(q*R+j)*K:(q*R+j+1)*K]) for j in range(c)) for q in range(r)]
    return i,[(t,normal(c,O,t) if reduce else None) for t in A]
def second(a):
    c,q,i,O,t,lim=a; k,f,ty,kd=parameters(c,O); K=k+f; R=18-c; C=2000; o=(ct.c_int*(R*K*C))(); st=(ct.c_longlong*60)(); z=time.time()
    r=lib().extend(c,k,f,ty,kd,ints([x for y in t for x in y]),ct.c_longlong(lim),o,ct.c_longlong(R*K*C),st)
    if r>C: raise RuntimeError('more complete tables than the list can hold')
    return q,r,list(st[:2*R+3]),time.time()-z,[[list(o[(u*R+j)*K:(u*R+j+1)*K]) for j in range(R)] for u in range(r)]
def is_law(c,O,s):
    "exact: solves the equations of a boundary law for the 30 classes of the table, with fractions"
    from fractions import Fraction as F
    X=[]
    for j in range(len(s[0])):
        sp=O[j] if j<len(O) else (0,)*c; u=[s[q][j] for q in range(c,18-c)]
        for e in ((1,-1) if j<len(O) else (1,)): X.append([e*sp[q] or s[q][j] for q in range(c)]+[-e*sp[q] or s[q][j] for q in range(c)]+u)
    M=[[F(1)]*30+[F(170)]]+[[F(x[a]*x[b]) for x in X]+[F(-10)] for a in range(18) for b in range(a)]; piv=[]; r=0
    for j in range(30):
        p=next((i for i in range(r,len(M)) if M[i][j]),None)
        if p is None: return False
        M[r],M[p]=M[p],M[r]; M[r]=[a/M[r][j] for a in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][j]: g=M[i][j]; M[i]=[a-g*b for a,b in zip(M[i],M[r])]
        r+=1
    return len({can(tuple(x)) for x in X})==30 and all(m[30]==0 for m in M[30:]) and all(M[i][30]>0 for i in range(30))
def known(c):
    "the lists of types for the symmetries of the known laws that exchange exactly c pairs, for 2c<18"
    import io,contextlib
    with contextlib.redirect_stdout(io.StringIO()): import laws30 as L
    out={}
    for plane,size in sorted(L.O,key=lambda t:t[1]):
        V={can(x) for w,x in L.law(plane,L.G0)}
        for g in L.aut:
            if L.act(g,plane)!=plane: continue
            for s in (0,1):
                p=[g[i%9]+9*((i//9)^s) for i in range(18)]; cy=[(i,p[i]) for i in range(18) if i<p[i]]
                if any(p[p[i]]!=i for i in range(18)) or len(cy)!=c: continue
                S=sorted(can(tuple((x[a]-x[b])//2 for a,b in cy)) for x in V if any(x[a]!=x[b] for a,b in cy)); assert S[::2]==S[1::2]; out[tuple(S[::2])]=1
    return [list(s) for s in out]
if __name__=='__main__':
    c=int(sys.argv[1]); NP=int(sys.argv[2]); kn='known' in sys.argv; lim=2*10**5 if kn else LIM; t0=time.time()
    L=known(c) if kn else [[tuple('0+-'.index(a) if a!='-' else -1 for a in s) for s in O] for O in json.load(open(f'swaps4_lists_{c}.json'))]
    L=[sorted(O,key=lambda s:(-sum(map(abs,s)),s)) for O in L]
    with Pool(NP) as P:
        A=[]; seen=set(); tot=0
        for i,o in P.imap(first,[(c,i,O,not kn) for i,O in enumerate(L)]):
            tot+=len(o)
            for t,z in o:
                if kn or z not in seen: seen.add(z); A.append((i,L[i],t))
        print('lists',len(L),'with tables',len({a[0] for a in A}),'tables of the pairs',tot,'up to names',len(A),'seconds',round(time.time()-t0),flush=True)
        found=stop=laws=0; rows=[0]*(2*(18-c)); mx=lg=0; J=[(c,q,i,O,t,lim) for q,(i,O,t) in enumerate(A)]
        for n,(q,r,st,t,o) in enumerate(P.imap_unordered(second,J)):
            found+=r; stop+=st[-2]; lg=max(lg,st[-1]); rows=[a+b for a,b in zip(rows,st)]; mx=max(mx,t); laws+=sum(is_law(c,A[q][1],s) for s in o)
            if n%50==49: print('done',n+1,'seconds',round(time.time()-t0),flush=True)
    print('tested and kept tables for each number of other sites:',', '.join(f'{rows[2*a]} {rows[2*a+1]}' for a in range(c,18-c) if rows[2*a]))
    print('RESULT: pairs',c,'complete tables',found,'of them laws',laws,'stopped at a limit',stop,'greatest list of rows',lg,'longest',round(mx),'seconds',round(time.time()-t0))
