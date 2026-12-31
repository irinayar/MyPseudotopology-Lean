"""controls: (1) a witness for every one of the types of eight classes that the balanced vectors exclude, computed again; (2) invariants inside the classes under symmetry; (3) damaged lists of finish.py must be rejected; (4) the function low is a lower bound for random weights"""
import numpy as np,pickle,time,random
from reader import *
t0=time.time(); Zo=np.load('orb8.npz'); s=Zo['sol']; keep={tuple(q) for q in np.load('filt8.npy').tolist()}
U=np.array([[1 if i in c else -1 for i in range(18)] for c in itertools.combinations(range(18),9) if 0 in c],np.int64); wz=wt(U@Zc.T).sum(1); print('balanced vectors',len(U))
ex=[q for q in s.tolist() if tuple(q) not in keep]; r=random.Random(5)
def wit(q):
    c=[924*k+int(a) for k in range(4) for a in PAIRS[q[k]]]; g=10*wz.copy()
    for a in c: g+=15*wt(U@X[a])
    return int(g.max())
from concurrent.futures import ProcessPoolExecutor
def many(L): return [wit(q) for q in L]
def key(rows):
    """multiset of the rows of |Gram matrix| with the four z"""
    M=np.r_[Zc,rows]; G=np.abs(M@M.T); return tuple(sorted(tuple([int(a) for a in sorted(g)]) for g in G))
def grp(v): return len({key(X[[924*k+int(a) for k in range(4) for a in PAIRS[q[k]]]+[3696+l[1],3696+l[2]]]) for q,l,_ in v})==1
if __name__=='__main__':
    with ProcessPoolExecutor(3) as exe:
        a=sum(exe.map(many,[ex[i:i+60] for i in range(0,len(ex),60)]),[]); print('excluded types',len(ex),'each has a balanced x with sum>80:',min(a)>160,'%.0f s'%(time.time()-t0),flush=True)
        b=sum(exe.map(many,[list(map(list,keep))[i:i+60] for i in range(0,len(keep),60)]),[]); print('kept types',len(keep),'none has one:',max(b)<=160,flush=True)
        O=pickle.load(open('five_orb.pkl','rb')); print('classes of ten',len(O),'invariants equal',sum(exe.map(grp,O,chunksize=50)),'sets',sum(map(len,O)),'%.0f s'%(time.time()-t0),flush=True)
    R=[]
    for n in (45,57,60,61,71,77,78): two,_,logs=pickle.load(open('last/%d.pkl'%n,'rb'))[1:4]; R+=[(w,two,L) for w,L in enumerate(logs)]
    n=0; kinds={}
    for z in range(240):
        x=r.choice(R); L=list(x[2]); i=r.randrange(len(L)); e=list(L[i]); k=e[0]
        if k in ('leaf','max'):
            m=r.choice(['smaller','drop','Q']) if k=='max' else r.choice(['drop','Q'])
            if m=='smaller':
                if e[5]<F(1,10): continue
                e[5]=e[5]*F(9,10); L[i]=tuple(e)
            elif m=='drop': del L[i]
            else: q=e[-2].copy(); q[7,7]-=2*10**7; q[0,1]+=10**7; q[1,0]+=10**7; e[-2]=q; L[i]=tuple(e)
        else: m='drop'; del L[i]
        bad=bool(whole(x[1],L,x[0])[1]); kinds.setdefault((k,m),[0,0])[bad]+=1
    print('damaged lists [accepted, rejected]; a list from which a bound was dropped may still be a proof',kinds,'%.0f s'%(time.time()-t0),flush=True)
    rng=np.random.default_rng(3); w=[]
    for z in range(200):
        x=r.choice(R); D=Reader(x[1],15); lv=[e for e in x[2] if e[0]=='leaf']; e=r.choice(lv); ch,caps,hi,Q,mu=e[1:6]; lo=D.low(ch,caps,hi,Q,mu); t=D.upper(ch,hi); v=np.zeros(9240)
        for p in range(10):
            if p in x[1]: v[x[1][p][0]]=v[x[1][p][1]]=150; continue
            c=[c for c in range(924*p,924*p+924) if t[c]>0 and not D.out[c] and D.u(c,t,hi)>0]; nn=caps.get(p,3)
            if len(c)<nn: continue
            for a in rng.choice(c,nn,replace=False): v[a]=rng.random()*float(D.u(int(a),t,hi))
        for a,l in ch.items(): v[a]=max(v[a],float(l))
        cnt=[(v[924*p:924*p+924]>0).sum() for p in range(10)]; val=float(((X*v[:,None]).T@X*Q).sum()-(RHS*np.asarray(Q)).sum())+sum(int(m)*(cnt[p]-caps[p]) for p,m in zip(caps,mu))+int(mu[-1])*(sum(cnt[p] for p in range(10) if p not in x[1])-15); w.append(val>=float(lo)-1e-3*abs(val) if all(cnt[p]<=caps[p] for p in caps) else True)
    print('random weights: bound respected',sum(w),'of',len(w))
