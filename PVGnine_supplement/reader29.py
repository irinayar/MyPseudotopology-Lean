"""Separate reader for the certificates of certify29.py.  Only integers and fractions, none of the other programs is imported.
A type: known patterns K (bit strings) with doubled weights w (unit 1/340).  Claim: no boundary law with exactly 29 patterns contains them so that all
other patterns are different from +-K.  The reader computes again the possible other patterns, the bounds of their weights and every row."""
import sys,pickle,zlib,time,numpy as np
from fractions import Fraction as Fr
from math import ceil
from multiprocessing import Pool
N=18; A=np.arange(1<<N,dtype=np.int64); PC=np.zeros(1<<N,np.int64)
for i in range(N): PC+=(A>>i)&1
BAL=A[PC==9]; FULL=(1<<N)-1
def vec(b): return [1 if b>>i&1 else -1 for i in range(N)]
def dot(b,c): return N-2*int(PC[b^c])
def kernel(R):                      # integer vectors, exact elimination
    M=[[Fr(x) for x in r] for r in R]; piv=[]; r=0
    for c in range(N):
        p=next((i for i in range(r,N) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; q=M[r][c]; M[r]=[x/q for x in M[r]]
        for i in range(N):
            if i!=r and M[i][c]!=0: q=M[i][c]; M[i]=[x-q*y for x,y in zip(M[i],M[r])]
        piv.append(c); r+=1
    out=[]
    for c in range(N):
        if c in piv: continue
        v=[Fr(0)]*N; v[c]=Fr(1)
        for i,p in enumerate(piv): v[p]=-M[i][c]
        d=1
        for x in v: d=d*x.denominator//np.gcd(d,x.denominator) if x else d
        v=[int(x*int(d)) for x in v]; assert all(sum(a*b for a,b in zip(r0,v))==0 for r0 in R); out.append(v)
    return out
def check(c):
    K,w,zb,yb,tree=c; k=len(K); X=[vec(b) for b in K]; assert len(set(K))==k and all(sum(x)==0 for x in X) and all(b^FULL not in K for b in K) and all(t>0 for t in w)
    R=[[(340 if a==b else -20)-sum(t*x[a]*x[b] for t,x in zip(w,X)) for b in range(N)] for a in range(N)]
    room=[160-sum(t*(dot(b,c)**2-4)//32 for t,c in zip(w,K)) for b in K]; assert all(((dot(b,c)**2-4)%32)==0 for b in K for c in K)
    ker=kernel(R); z=BAL.copy()     # every other pattern is orthogonal to the kernel of R, as R is the sum of v z z^T
    for v in ker:
        s=np.zeros(len(z),np.int64)
        for i in range(N): s+=v[i]*(2*((z>>i)&1)-1)
        z=z[s==0]
    for b,r in zip(K,room):
        d=N-2*PC[z^b]; ok=np.abs(d)<N
        if r<=0: ok&=(d*d-4)//32==0
        z=z[ok]
    if any(r<0 for r in room): return 'budget',0
    if not set(z.tolist())<=set(zb): return 'FALSE: candidates',0
    n=len(zb)
    if n==0: return ('no candidate',0) if k<29 else ('FALSE',0)
    assert len(set(zb))==n; Z=np.array([vec(b) for b in zb],dtype=np.int64); L=340-sum(w); M=[-sum(t*x[a] for t,x in zip(w,X)) for a in range(N)]; left=29-k; assert L>0
    Y=np.frombuffer(zlib.decompress(yb),dtype=np.int8).reshape(n,N).astype(np.int64); RR=np.array(R,dtype=np.int64); ub=[]
    for t,b in enumerate(zb):
        m=Fr(16)
        for c,p,r in zip(K,w,room):
            d=dot(b,c); e=(d*d-4)//32; u=(d+2)//4
            if e>0: m=min(m,Fr(r,e))
            if 5+u>0: m=min(m,Fr(180,5+u)-p)
        y=Y[t]; d=int(y@Z[t])**2
        if d: m=min(m,Fr(int(y@RR@y),d))
        ub.append(m)
    if any(m<0 for m in ub): return 'negative bound',0
    ubf=ub; one=np.ones(n,np.int64); nil=np.zeros(n,np.int64); cache={}
    def least(sel,w4):
        m=max([ub[t] for t in np.flatnonzero(sel)],default=Fr(0))
        if w4<=0: return 0
        return 99 if m==0 else ceil(Fr(w4,4)/m)
    def row(name):                  # coefficients of the weights, coefficients of the numbers g, lower and upper bound (None: no bound)
        if name in cache: return cache[name]
        q=name[0]
        if q=='e': a,b=name[1:]; o=(Z[:,a]*Z[:,b],nil,R[a][b],R[a][b])
        elif q=='t': o=(one,nil,L,L)
        elif q=='m': a=name[1]; o=(Z[:,a],nil,M[a],M[a])
        elif q=='v': t=name[1]; e=nil.copy(); f=nil.copy(); e[t]=ub[t].denominator; f[t]=-ub[t].numerator; o=(e,f,None,0)
        elif q=='n': o=(nil,one,left,left)
        elif q=='s': a,s=name[1:]; c=Z[:,a]==s; h=sum(x[a]==s for x in X); o=(nil,c.astype(np.int64),max(13-h,least(c,2*(L+s*M[a]))),16-h)
        elif q=='p': a,b,s,t=name[1:]; c=(Z[:,a]==s)&(Z[:,b]==t); h=sum(x[a]==s and x[b]==t for x in X); o=(nil,c.astype(np.int64),max(6-h,least(c,L+s*M[a]+t*M[b]+s*t*R[a][b])),11-h)
        elif q=='c': a,b=name[1:]; h=sum(x[a]*x[b] for x in X); o=(nil,Z[:,a]*Z[:,b],-5-h,5-h)
        elif q=='g': t=name[1]; f=nil.copy(); f[t]=1; o=(nil,f,0,1)
        else: raise ValueError(q)
        cache[name]=o; return o
    ends=0
    def walk(t,bd):
        nonlocal ends
        if t[0]=='B':
            _,name,k0,l,r=t; k0=int(k0); assert name[0] in 'nspcg' and not row(name)[0].any(); lo,hi=bd.get(name,(None,None)); b=dict(bd); b[name]=(lo,k0 if hi is None else min(hi,k0)); ok=walk(l,b)
            b=dict(bd); b[name]=(k0+1 if lo is None else max(lo,k0+1),hi); return ok and walk(r,b)
        ends+=1; cv=np.zeros(n,object); cg=np.zeros(n,object); low=0
        for name,c in t[1]:
            c=int(c); e,f,lo,hi=row(name)
            if name in bd:
                l2,h2=bd[name]; lo=l2 if lo is None else lo if l2 is None else max(lo,l2); hi=h2 if hi is None else hi if h2 is None else min(hi,h2)
            v=lo if c>0 else hi
            if v is None: return False
            low+=c*v; cv+=c*e.astype(object); cg+=c*f.astype(object)
        top=Fr(0); glo=[0]*n; ghi=[1]*n
        for name,(l2,h2) in bd.items():
            if name[0]=='g': j=name[1]; glo[j]=max(0,l2 or 0); ghi[j]=1 if h2 is None else min(1,h2)
        for j in range(n):
            if cv[j]>0: top+=cv[j]*ub[j]
            if cg[j]: top+=cg[j]*(ghi[j] if cg[j]>0 else glo[j])
        return top<low
    return ('proof' if walk(tree,{}) else 'FALSE: tree'),ends
def job(a):
    j,c=a
    try: return j,len(c[0]),*check(c)
    except Exception as e: return j,len(c[0]),'FALSE: '+repr(e),0
if __name__=='__main__':
    from collections import Counter
    o=pickle.load(open(sys.argv[2],'rb'))[0]; T=pickle.load(open(sys.argv[3],'rb')); t0=time.time(); r=[]       # certificates, types
    same=all([sum(1<<i for i in range(N) if x[1+i]==1) for x in T[j]]==list(c[0]) and [x[0] for x in T[j]]==list(c[1]) for j,c in o.items())
    with Pool(int(sys.argv[1])) as p:
        for x in p.imap_unordered(job,list(o.items()),chunksize=4):
            r.append(x)
            if len(r)%2000==0: print(len(r),'%.0f s'%(time.time()-t0),flush=True)
    print('types',len(T),'certificates',len(o),'they belong to these types',same,'without a certificate',[j for j in range(len(T)) if j not in o]); print('(patterns, result): number',dict(Counter((x[1],x[2]) for x in r)),'ends',sum(x[3] for x in r),'%.0f s'%(time.time()-t0))
