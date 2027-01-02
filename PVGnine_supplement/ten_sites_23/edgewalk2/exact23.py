# Exact test (own implementation): for an 18-pattern vertex law T on 10 sites, list every 5-set P of outside
# patterns whose images in Q^45/span(A_T) are linearly dependent, and decide exactly whether some has a
# relation with all coefficients > 0 (that would give a law with support exactly T u P, 23 patterns).
# Step 1: exact quotient coordinates (Fractions). Step 2: necessary filter modulo a prime after a random
# projection to D coordinates (an integer dependence stays a dependence mod p, so no dependent set is lost).
# Step 3: exact integer elimination of every candidate.
import itertools,json,sys,math,random,time
import numpy as np
from fractions import Fraction as F
n=10; V=list(itertools.combinations(range(n),5))
A=[[int(i in t and j in t) for t in V] for i,j in itertools.combinations(range(n),2)]
def quotient(T):
    M=[[F(r[c]) for c in T]+[F(r[c]) for c in range(252) if c not in T] for r in A]
    m=len(T); row=0
    for c in range(m):
        k=next(k for k in range(row,45) if M[k][c]!=0); M[row],M[k]=M[k],M[row]
        pv=M[row][c]; M[row]=[x/pv for x in M[row]]
        for i in range(45):
            if i!=row and M[i][c]!=0:
                f=M[i][c]; M[i]=[x-f*y for x,y in zip(M[i],M[row])]
        row+=1
    assert row==m
    Q=[]
    for j in range(252-m):
        v=[M[i][m+j] for i in range(m,45)]; d=math.lcm(*(x.denominator for x in v)); w=[int(x*d) for x in v]
        g=math.gcd(*w); assert g>0; Q.append([x//g for x in w])
    return Q
def rank_rel(vecs):
    # exact: returns list of integer relations (basis of the kernel) of the columns vecs
    k=len(vecs); M=[[F(vecs[j][i]) for j in range(k)] for i in range(len(vecs[0]))]
    piv=[]; r=0
    for c in range(k):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; pv=M[r][c]; M[r]=[x/pv for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                f=M[i][c]; M[i]=[x-f*y for x,y in zip(M[i],M[r])]
        piv.append(c); r+=1
    free=[c for c in range(k) if c not in piv]; rels=[]
    for f0 in free:
        v=[F(0)]*k; v[f0]=F(1)
        for i,c in enumerate(piv): v[c]=-M[i][f0]
        rels.append(v)
    return rels
def positive_combo(rels):
    # is there a kernel vector with all entries > 0 ? (kernel dim 1 or 2, exact)
    if not rels: return False
    if len(rels)==1:
        v=rels[0]; return all(x>0 for x in v) or all(x<0 for x in v)
    a,b=rels; assert len(rels)==2
    for s in (1,-1):                      # vectors s*b + t*a, t real
        lo,hi=-math.inf,math.inf; ok=True
        for x,y in zip(a,b):
            if x==0:
                if s*y<=0: ok=False
            elif x>0: lo=max(lo,-s*y/x)
            else: hi=min(hi,-s*y/x)
        if ok and lo<hi: return True
    return False
if __name__=='__main__':
    Ts=json.load(open(sys.argv[1])); which=int(sys.argv[2]); T=Ts[which]; assert len(T)==18
    t0=time.time(); Q=quotient(T); N=len(Q); print('support',which,'outside',N,'dim',len(Q[0]),flush=True)
    P=1000003; D=9; rng=random.Random(20270101+which)
    R=np.array([[rng.randrange(P) for _ in range(len(Q[0]))] for _ in range(D)],dtype=object)
    X=np.array([[sum(int(a)*b for a,b in zip(R[d],q))%P for d in range(D)] for q in Q],dtype=np.int64)
    INV=np.zeros(P,dtype=np.int64); INV[1]=1
    for a in range(2,P): INV[a]=(P-(P//a)*INV[P%a]%P)%P
    W=np.array([rng.randrange(1,1<<23) for _ in range(D)],dtype=np.int64)
    def elim(Y,i):
        nz=np.flatnonzero(Y[i]); assert len(nz), 'dependent prefix'
        a=nz[0]; b=INV[Y[i,a]]; Z=Y.copy(); c=(Z[i+1:,a]*b)%P
        Z[i+1:]=(Z[i+1:]-(c[:,None]*Y[i][None,:])%P)%P; return Z
    cand=set(); ar=np.arange(N)
    for i in range(N-4):
        Y1=elim(X,i)
        for j in range(i+1,N-3):
            Y2=elim(Y1,j)[j+1:]; M=len(Y2)              # rows j+1..N-1, local index 0..M-1
            nzm=Y2!=0; assert nzm.any(axis=1).all(), 'dependent prefix'
            a=nzm.argmax(axis=1); b=INV[Y2[np.arange(M),a]]
            c=(Y2[:,a].T*b[:,None])%P                    # c[k,l] = Y2[l,a_k]*b_k
            Z=(Y2[None,:,:]-(c[:,:,None]*Y2[:,None,:])%P)%P   # Z[k,l] = residual of l after k
            nz=Z!=0; anyz=nz.any(axis=2); f=nz.argmax(axis=2)
            lead=np.take_along_axis(Z,f[:,:,None],axis=2)[:,:,0]
            Zn=(Z*INV[lead][:,:,None])%P
            key=np.where(anyz,(Zn*W).sum(axis=2),-1)
            kk,ll=np.triu_indices(M,1); kv=key[kk,ll]
            order=np.lexsort((kv,kk)); kk,ll,kv=kk[order],ll[order],kv[order]
            same=(kk[1:]==kk[:-1])&(kv[1:]==kv[:-1])
            # runs of equal (k,key): all pairs inside a run
            starts=np.flatnonzero(np.r_[True,~same]); ends=np.r_[starts[1:],len(kk)]
            for s_,e_ in zip(starts,ends):
                k0=kk[s_]
                if kv[s_]==-1:                              # zero residuals: pair with every other l>k
                    for z in ll[s_:e_]:
                        for l in range(k0+1,M):
                            if l!=z: cand.add(tuple(sorted((i,j,j+1+k0,j+1+z,j+1+l))))
                elif e_-s_>1:
                    for x,y in itertools.combinations(ll[s_:e_],2): cand.add((i,j,j+1+k0,j+1+x,j+1+y))
        if i%10==0: print('i',i,'candidates',len(cand),round(time.time()-t0),'s',flush=True)
    dep=0; pos5=0; pos4=set(); nul={}
    for c in sorted(cand):
        rels=rank_rel([Q[x] for x in c]); nul[len(rels)]=nul.get(len(rels),0)+1
        if rels:
            dep+=1
            if positive_combo(rels): pos5+=1
            for sub in itertools.combinations(c,4):
                r4=rank_rel([Q[x] for x in sub])
                if r4 and positive_combo(r4): pos4.add(sub)
    print('support',which,'filtered',len(cand),'nullity counts',nul,'dependent fives',dep,
          'positive fives',pos5,'positive fours',len(pos4),round(time.time()-t0),'s',flush=True)
