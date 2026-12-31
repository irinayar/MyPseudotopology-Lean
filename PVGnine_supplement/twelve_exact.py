# separate reading of one certificate with plain Python integers, written from the conditions (a)-(e), not from Checker
import numpy as np, twelve as tw, itertools
A=np.load('twelve_roots.npy')
def exact(ty,cols,rows):
    """cols: sets T (12-bit) at this node; rows: certificate lines. returns (all conditions valid, 8*sum min(0,A)-B)"""
    ty=[int(t) for t in ty]; g=[t>>4 for t in ty]
    # patterns at the sites i,j,k1..k4 and at the chosen sites, as +-1; value at i is +1 for group 0... the sign of a whole group does not matter for (d) only if it is right, so use g=1 -> -1, as the program
    val=lambda x,diff: (1 if g[x]==0 else -1)*(-1 if diff else 1)
    S6=[[val(x,0) for x in range(12)]]*2+[[val(x,ty[x]>>r&1) for x in range(12)] for r in range(4)]
    SC=[[val(x,T>>x&1) for x in range(12)] for T in cols]; R=12-len(cols); need=[9-bin(ty[x]&15).count('1')-sum(T>>x&1 for T in cols) for x in range(12)]
    tot=[0]*12; B=0; good=True
    for c in rows:
        c=[int(a) for a in c]; l=c[2]+(c[3]<<31); k=c[0]
        if k==1: a=[int(g[x]==c[4]) for x in range(12)]; b=40; eq=True
        elif k==2: a=[ty[x]>>c[4]&1 for x in range(12)]; b=45; eq=True
        elif k==3: j=c[10:].index(1); a=[cols[j]>>x&1 for x in range(12)]; b=45; eq=True
        elif k==4:
            co=c[4:10]+c[10:10+len(cols)]; st=S6+SC; good&=not any(c[10+len(cols):]); K=c[1]; s=sum(co); q=sum(o*o for o in co)
            F=[sum(o*(v[x]==1) for o,v in zip(co,st))-K for x in range(12)]; a=[f*(f-1) for f in F]; b=40*s*s+45*q-85*(2*K+1)*s+170*K*(K+1); eq=False
        else:
            def prods(x,y):      # all products x.y that are still possible
                p=sum(v[x]*v[y] for v in S6+SC); out=[]
                for both in range(R+1):
                    ox=need[x]-both; oy=need[y]-both; no=R-both-ox-oy
                    if min(ox,oy,no)>=0: z=both+no-ox-oy; out.append(p+(z if g[x]==g[y] else -z))
                return out
            eq=False
            if k==5: x,y,u=c[4],c[5],c[1]; good&=x!=y and all((p+2)//4>=u>=1 for p in prods(x,y)); a=[5+u if t in(x,y) else 0 for t in range(12)]; b=90
            else: x=c[4]; a=c[10:]; b=80; good&=all(0<=a[y]<=min([(p*p-4)//32 for p in (prods(x,y) if y!=x else [18])]) for y in range(12))
        good&=eq or l>=0
        for x in range(12): tot[x]+=l*a[x]
        B+=l*b
    return good,8*sum(min(0,t) for t in tot)-B
if __name__=='__main__':
    F=tw.Checker.flush; rng=np.random.default_rng(1); st={'n':0,'bad':0,'min':10**30,'acc':0,'rej':0,'dif':0}
    def flush(s,ne,nk):
        E=tw.EB[:ne].tolist(); of=np.r_[0,np.cumsum(tw.EB[:ne,2])]; pre=[list(a) for a in [s.st[-1][0]]][0]; jobs=[]
        for i,(c,T,n) in enumerate(E):
            if c in(1,4,5): jobs.append((i,pre+[T] if c==1 else list(pre)))
            if c==2: pre=pre+[T]
            if c==3: pre=pre[:-1]
        for i,q in jobs:
            r=tw.CB[of[i]:of[i+1]].tolist(); ok,m=exact(s.ty,q,r); st['n']+=1; st['bad']+=not(ok and m>0); st['min']=min(st['min'],m)
            if rng.random()<.2:       # double one multiplier: compare Checker.cert with this reading
                t=int(rng.integers(len(r))); r2=[list(a) for a in r]; l=2*(r[t][2]+(r[t][3]<<31)); r2[t][2]=l&0x7fffffff; r2[t][3]=l>>31; ok2,m2=exact(s.ty,q,r2)
                Es=tw.EB[0].copy(); Cs=tw.CB[:len(r)].copy(); K=object.__new__(tw.Checker); K.__dict__.update(s.__dict__); K.err=[]
                tw.EB[0]=[E[i][0],E[i][1],len(r)]; tw.CB[:len(r)]=r2; P=np.zeros((1,12),np.int64); P[0,:len(q)]=q; K.cert(1,len(r),P,np.array([len(q)])); tw.EB[0]=Es; tw.CB[:len(r)]=Cs
                a=not K.err; st['acc' if a else 'rej']+=1; st['dif']+=a!=(ok2 and m2>0)
        return F(s,ne,nk)
    tw.Checker.flush=flush
    for root in (385,3324,8,279,4644): a=tw.job((root,A[root])); print(root,a[:4],st,flush=True)
