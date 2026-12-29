# Independent check of the certificates in cert/*.json.  Integers and Python lists only; nothing is taken from heavyc.py.
# Unknowns for the candidates x in H: z_x in {0,1} (x used with p_x>3) and f_x=2(p_x-3)^+, 0<=f_x<=U_x z_x.  A certificate is a tree of 0/1 choices of z;
# at every leaf a nonnegative integer combination of valid inequalities a.(f,z)<=b has min a.(f,z) over the box larger than b.
import json,sys,glob,itertools
D=json.load(open("structures_18.json")); N=range(18)
V=[[1]+[-1]*17 for _ in range(24310)]
for v,s in zip(V,itertools.combinations(range(1,18),8)):
    for i in s: v[i]=1
def form(A,v):
    nz=[i for i in N if v[i]]; return sum(v[i]*sum(A[i][j]*v[j] for j in nz) for i in nz)
def check(num,leaves):
    d,parts,size,E,_=D[num]; lab=sum(([b]*k for b,k in enumerate(size)),[]); assert len(lab)==18; c=[1 if parts[b]=="A" else -1 for b in lab]
    J={frozenset(e) for e in E}
    C=[[28 if i==j else 4*(1 if lab[i]==lab[j] else -c[i]*c[j] if frozenset((lab[i],lab[j])) in J else 0)-1+c[i]*c[j] for j in N] for i in N]
    assert all(sum(r)==0 for r in C); M=[[4*C[i][j]-90*(i==j)+5 for j in N] for i in N]     # M=4Q
    B={};K={}                                              # 2*budget and 4*number of classes with x_i x_j=a, x_i x_k=b
    for i,j,k in itertools.combinations(N,3):
        for a in(1,-1):
            for b in(1,-1): B[i,j,k,a,b]=27+a*M[i][j]+b*M[i][k]+a*b*M[j][k]; K[i,j,k,a,b]=28+a*C[i][j]+b*C[i][k]+a*b*C[j][k]
    tr=list(itertools.combinations(N,3)); H=[];U=[]
    for v in V:
        u=16
        for t in tr:
            i,j,k=t; w=B[i,j,k,v[i]*v[j],v[i]*v[k]]
            if w<u:
                u=w
                if u<=6: break
        if u>6: H.append(v); U.append(u-6)
    h=len(H); dot=lambda x,y:sum(map(int.__mul__,x,y)); w=lambda x,y:(dot(x,y)**2-4)//32
    R=[[3*C[i][j]-2*M[i][j] for j in N] for i in N]
    def row(t):
        k,*a=t
        if k=="ez": r=[0]*(2*h); r[a[0]]=1; r[h+a[0]]=-U[a[0]]; return r,0
        if k in("lo","up","ct"):
            i,j,l,p,q=a; m=[int(x[i]*x[j]==p and x[i]*x[l]==q) for x in H]; b=B[tuple(a)]; n=K[tuple(a)]
            if k=="lo": return [-2*y for y in m]+[0]*h,3*n-2*b        # sum p <= 3N+sum(p-3)^+
            if k=="up": return m+[6*y for y in m],b                    # sum over z (3+e) <= budget
            return [0]*h+[4*y for y in m],n
        if k=="y":
            y=V[a[0]]; t32=form(C,y)-432; return [-16*w(y,x) for x in H]+[0]*h,960-5*t32
        if k in("w0","w1"):
            y=H[a[0]]; t32=form(C,y)-432; W=[w(y,x) for x in H]; assert W[a[0]]==10; o=[0 if i==a[0] else W[i] for i in range(h)]
            if k=="w0": return [0]*h+[32*q for q in o],t32
            r=[16*q for q in o]; r[a[0]]=160; return r+[96*q for q in o],8*t32-960
        s=[dot(a,x)**2 for x in H]
        if k=="C": return [0]*h+s,form(C,a)
        if k=="M": return s+[6*q for q in s],4*form(M,a)
        assert k=="R"; return [-q for q in s]+[0]*h,2*form(R,a)
    # the leaves must cover all 0/1 choices
    assert sum(2**sum(l!=u for l,u in zip(lo,hi)) for lo,hi,_ in leaves)==2**h
    for (l1,h1,_),(l2,h2,_) in itertools.combinations(leaves,2): assert any(a>d or b>c for a,b,c,d in zip(l1,l2,h1,h2))
    memo={}
    for lo,hi,co in leaves:
        g=[0]*(2*h); rhs=0
        for lam,t in co:
            assert lam>0 and isinstance(lam,int)
            if t[0] in("w0","w1"): assert lo[t[1]]==1
            k=tuple(t)
            if k not in memo: memo[k]=row(t)
            r,b=memo[k]; rhs+=lam*b
            for i,q in enumerate(r): g[i]+=lam*q
        L=[0]*h+lo; T=U+hi
        assert sum(min(q*l,q*u) for q,l,u in zip(g,L,T))>rhs
    return h,len(leaves)
if __name__=="__main__":
    F=sorted(glob.glob("cert/*.json"))[int(sys.argv[1])::int(sys.argv[2])]
    for f in F: num,le=json.load(open(f)); print(num,D[num][0],*check(num,le),"ok",flush=True)
