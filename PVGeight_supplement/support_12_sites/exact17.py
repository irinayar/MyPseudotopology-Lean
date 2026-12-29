"""Third program: every system solved in integers (Cramer's rule, int64), no floating point.
Multiply by 36: (36-a_y)p_y + 6 sum w p = 108-18a_y.  Row lengths are at most sqrt(36^2+5*18^2)=54.0, right sides at most 108,
so all determinants are below 54^5*265 < 2^37 in absolute value and int64 is exact.
Usage: run part parts | join parts"""
import itertools,pickle,sys,time
from fractions import Fraction as F
import numpy as np
t0=time.time()
def det(M):                      # M: list of rows, each a list of int64 arrays; Laplace expansion over column subsets
    b=len(M); D={0:1}
    for r in range(b):
        N={}
        for S,v in D.items():
            for c in range(b):
                if not S>>c&1:
                    sg=-1 if bin(S>>(c+1)).count("1")&1 else 1; T=S|1<<c; N[T]=N.get(T,0)+sg*v*M[r][c]
        D=N
    return D[(1<<b)-1]
def rat(W,a):
    b=len(a); M=[[F(6*W[i][j])+(36-a[i] if i==j else 0) for j in range(b)]+[F(108-18*a[i])] for i in range(b)]; r=0; piv=[]
    for c in range(b):
        q=next((x for x in range(r,b) if M[x][c]!=0),None)
        if q is None: continue
        M[r],M[q]=M[q],M[r]; f=M[r][c]; M[r]=[x/f for x in M[r]]
        for x in range(b):
            if x!=r and M[x][c]!=0: f=M[x][c]; M[x]=[u-f*v for u,v in zip(M[x],M[r])]
        piv.append(c); r+=1
    return M,r,piv
if sys.argv[1]=="run":
    part,parts=int(sys.argv[2]),int(sys.argv[3]); out=[]; sing=[]; cnt=0; mx=0
    LV={b:np.array([a for a in itertools.product(range(6),repeat=b) if sum(a)+b<=15],dtype=np.int64) for b in range(1,7)}
    for W in pickle.load(open("cores.pkl","rb"))[part::parts]:
        b=len(W); s=W.sum(1); a=LV[b]; d=a+s; ok=(d>=2).all(1)
        if b==6: ok&=(d<=5).sum(1)==3
        a=a[ok]; d=d[ok]
        if not len(a): continue
        cnt+=len(a); o=np.ones(len(a),dtype=np.int64); M=[[36-a[:,i] if i==j else 6*int(W[i][j])*o for j in range(b)] for i in range(b)]; c=[108-18*a[:,i] for i in range(b)]
        D=det(M)*o; sing+=[(W.tolist(),x.tolist()) for x in a[D==0]]; g=D!=0; e=0*o; sg=np.sign(D)
        for j in range(b):
            n=det([[c[i] if k==j else M[i][k] for k in range(b)] for i in range(b)])*sg; g=g&(n>0); e=e+(d[:,j]-1)*n; mx=max(mx,int(abs(n).max()))
        g=g&(e<=7*abs(D))
        for t in np.nonzero(g)[0]: out.append((b+int(a[t].sum()),F(int(e[t]),int(abs(D[t]))),W.tolist(),a[t].tolist()))
    pickle.dump((out,sing),open(f"ex_{part}.pkl","wb")); print(part,"systems",cnt,"singular",len(sing),"kept",len(out),"largest numerator",mx,f"{time.time()-t0:.0f}s")
else:
    A=[];N=[]
    for q in range(int(sys.argv[2])): o,n=pickle.load(open(f"ex_{q}.pkl","rb")); A+=o; N+=n
    P=0
    for W,a in N:
        b=len(a); M,r,piv=rat(W,a)
        if any(M[x][b]!=0 for x in range(r,b)): continue
        fr=[c for c in range(b) if c not in piv]; assert len(fr)==1; f=fr[0]; lo,hi=F(0),None; dead=False
        for x in range(r):
            c,v=M[x][b],-M[x][f]
            if v>0: lo=max(lo,-c/v)
            elif v<0: hi=-c/v if hi is None else min(hi,-c/v)
            elif c<=0: dead=True
        if dead or (hi is not None and lo>=hi): continue
        p0=[F(0)]*b; v0=[F(0)]*b; v0[f]=F(1)
        for x,c in enumerate(piv): p0[c]=M[x][b]; v0[c]=-M[x][f]
        d=[sum(W[i])+a[i]-1 for i in range(b)]; e0=sum(x*y for x,y in zip(d,p0)); assert sum(x*y for x,y in zip(d,v0))==0
        P+=1; print("singular with positive solutions: vertices",b+sum(a),"contribution",e0,float(e0)) if e0<=7 or P<=3 else None
        if e0<=7: A.append((b+sum(a),e0,W,a))
    B={(x[0],x[1]) for x in A}; C=set()
    for q in range(10):
        for x in pickle.load(open(f"comp_{q}.pkl","rb")): C.add((x[0],x[1]))
    print("kept",len(A),"different",len(B),"same as first program",B==C,"singular",len(N),"of these with positive solutions",P)
    L=sorted((e,n) for n,e in B); print(", ".join(f"{e}({n})" for e,n in L)); E=[e for e,n in L]
    for T in (1,4,7): print("target",T,"hits",sum(sum(c)==T for k in range(1,4) for c in itertools.combinations_with_replacement(E,k)),"four parts exceed 7:",4*E[0]>7)
