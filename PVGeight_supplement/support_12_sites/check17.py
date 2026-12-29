"""Second program for the shapes: no use of the excess bounds for single vertices, and no bound on their number.
All connected cores with at most 6 vertices (weights 1,3), all leaf counts, vertices <= 15.  Keep p>0, excess<=7+tolerance.
Also checks with random cores of 7 and 8 vertices.  Usage: gen | run part parts | join parts"""
import itertools, pickle, sys, time
import numpy as np
t0=time.time(); VM=15; mode=sys.argv[1]
if mode=="gen":
    cur=[np.zeros((1,1),int)]; allc=list(cur)
    for b in range(2,7):
        rng=np.random.default_rng(b); val=rng.integers(1,2**40,size=(4,)); seen={}
        for A in cur:
            for v in itertools.product((0,1,3),repeat=b-1):
                if not any(v): continue
                M=np.zeros((b,b),int); M[:-1,:-1]=A; M[-1,:-1]=v; M[:-1,-1]=v
                # colour refinement label, kept with a full list per label (duplicates are harmless)
                c=[0]*b
                for _ in range(3): c=[hash((c[i],tuple(sorted((int(M[i][j]),c[j]) for j in range(b) if M[i][j])))) for i in range(b)]
                o=sorted(range(b),key=lambda i:c[i]); key=tuple(M[np.ix_(o,o)].ravel()); seen[key]=M
        cur=list(seen.values()); allc+=cur; print(b,len(cur),f"{time.time()-t0:.0f}s",flush=True)
        if b==6: break
    pickle.dump(allc,open("cores2.pkl","wb"))
if mode=="run":
    part,parts=int(sys.argv[2]),int(sys.argv[3]); out=[]; near=[]; cnt=0; TL=float(sys.argv[4]); done=0; mine=pickle.load(open("cores2.pkl","rb"))[part::parts]
    LV={b:np.array([a for a in itertools.product(range(7),repeat=b) if sum(a)+b<=VM]) for b in range(1,7)}
    def test(W,lv):
        global cnt
        b=len(W); s=W.sum(1); a=lv[(lv+s>=2).all(1)]
        if not len(a): return
        M=np.repeat(W[None]/6.0,len(a),0); M[:,range(b),range(b)]+=1-a/36; cnt+=len(a); D=abs(np.linalg.det(M)); near.extend((W.tolist(),x.tolist()) for x in a[D<1e-7]); a=a[D>=1e-7]; M=M[D>=1e-7]
        p=np.linalg.solve(M,(3*(1-a/6))[...,None])[...,0]; e=((a+s-1)*p).sum(1)
        for j in np.nonzero((p>1e-9).all(1)&(e<=7+1e-6))[0]: out.append((b+int(a[j].sum()),round(float(e[j]),8)))
    for W in mine:
        if time.time()-t0>TL: break
        test(W,LV[len(W)]); done+=1
    big=0; r=np.random.default_rng(part)
    while time.time()-t0<TL+8:
        b=int(r.integers(7,9)); W=np.triu(r.choice([0,0,0,1,1,3],size=(b,b)),1); W=W+W.T; lv=r.integers(0,3,size=(400,b)); lv=lv[lv.sum(1)+b<=VM]; k=len(out); test(W,lv); big+=len(lv); assert len(out)==k,(W,)
    pickle.dump((out,near),open(f"chk_{part}.pkl","wb")); print(part,"cores",done,"of",len(mine),"systems",cnt,"near-singular",len(near),"random large",big,f"{time.time()-t0:.0f}s")
if mode=="join":
    A=set(); N=[]
    for q in range(int(sys.argv[2])): o,n=pickle.load(open(f"chk_{q}.pkl","rb")); A|=set(o); N+=n
    B=set()
    for q in range(10):
        for x in pickle.load(open(f"comp_{q}.pkl","rb")): B.add((x[0],round(float(x[1]),8)))
    print("second program",len(A),"first",len(B),"equal",A==B,"near-singular",len(N)); print(sorted(B,key=lambda t:t[1]))
    # near-singular systems: excess of any solution is 18n-7m; decide exactly
    from fractions import Fraction as F
    import sympy
    keep=0
    for W,a in N:
        b=len(a); M=sympy.Matrix(b,b,lambda i,j: sympy.Rational(W[i][j],6)+(1-sympy.Rational(a[i],36) if i==j else 0)); c=sympy.Matrix([3*(1-sympy.Rational(x,6)) for x in a])
        try: sol,par=M.gauss_jordan_solve(c)
        except ValueError: continue
        e=sympy.simplify(sum((sum(W[i])+a[i]-1)*sol[i] for i in range(b))); assert not e.free_symbols
        if e<=7: keep+=1; print("low excess, singular:",W,a,e,[str(x) for x in sol])
    print("singular with excess<=7:",keep,f"{time.time()-t0:.0f}s")
