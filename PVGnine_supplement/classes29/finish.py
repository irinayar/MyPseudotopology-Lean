"""The 112 types of ten classes that are left after cert10.py.  For each of them there are six cases: one of the other five splits has exactly two classes, or all five have exactly three.
Linear programs give upper bounds for single weights, split by split, and then a contradiction.  Every bound and every contradiction is stored in whole numbers; reader.py checks them.
  python finish.py 12          writes last/N.pkl; finished types are skipped"""
import sys,os,time,pickle
from concurrent.futures import as_completed
from tree import *
def forced(two4,p,a,b):
    """does R>=0 force the weights 15/2,15/2 of the fifth pair?  s,t: the forms k.(x+x'), k.(x-x') on the kernel of the rest"""
    K=kernel({**two4,p:(a,b,150)}); s,t=K@(ALL[a]+ALL[b]),K@(ALL[a]-ALL[b]); s0,t0=bool(s.any()),bool(t.any()); return bool((np.outer(s,t)-np.outer(t,s)).any()) or s0!=t0
def case(two,K,caps):
    log=[]; hi={}; k,d=leaf(two,{},caps,15,K,hi); order=None
    while True:
        if k=='closed': log.append(('leaf',{},dict(caps),dict(hi),d[0],d[1])); return log
        assert k=='open',k
        if order is None: order=sorted([p for p in range(10) if p not in two],key=lambda p:(SPL[d[0]]==p).sum())
        assert order,'not closed'
        p=order.pop(0); xs=[int(a) for a in d[0] if SPL[a]==p]; _,out=leaf(two,{},caps,15,K,hi,xs); new={}
        for a,(f,(Q,mu)) in out.items():
            b=-value(two,{},caps,15,Q,mu,hi,a)/(2*10**6); h=max(Fr(int(np.floor(float(b)*1000))+1,1000),Fr(0))
            if h<hi.get(a,d[2][a])-Fr(1,10): new[a]=h; log.append(('max',{},dict(caps),dict(hi),a,h,Q,mu))
        hi.update(new)
        if p in caps:
            t,s,_=bounds(two,{}); u={a:min(Fr(1600-int(s[a]),10),hi.get(a,Fr(160))) for a in xs}; l=300-sum(sorted(u.values(),reverse=True)[:caps[p]-1]); off=[a for a in xs if u[a]<l]
            if off: log.append(('light',{},dict(caps),dict(hi),p,off)); hi.update({a:Fr(0) for a in off})
        k,d=leaf(two,{},caps,15,K,hi)
def job(n,q,l):
    t0=time.time(); base={k:(924*k+int(P[q[k]][0]),924*k+int(P[q[k]][1]),150) for k in range(4)}; p=4+l[0]; a,b=3696+l[1],3696+l[2]; cert=[]; lo=150
    if not forced(base,p,a,b):
        lo=140; K=kernel(base); c=[]
        for x,o in ((a,b),(b,a)):
            _,out=leaf(base,{o:140},{p:2},17,K,{},[x]); Q,mu=out[x][1]; c.append((x,o,Q,mu,-value(base,{o:140},{p:2},17,Q,mu,{},x)/(2*10**6)))
        if max(v[4] for v in c)<154: lo=146; cert=[v[:4] for v in c]
    two={**base,p:(a,b,lo)}; K=kernel(two); op=[r for r in range(10) if r not in two]; return n,two,cert,[case(two,K,c) for c in [{r:2} for r in op]+[{r:3 for r in op}]],time.time()-t0
if __name__=='__main__':
    os.makedirs('last',exist_ok=True); B=pickle.load(open('cert10.pkl','rb'))[2]; t0=time.time(); J=[(n,*b) for n,b in enumerate(B) if not os.path.exists('last/%d.pkl'%n)]
    with ProcessPoolExecutor(int(sys.argv[1])) as ex:
        for f in as_completed([ex.submit(job,*j) for j in J]):
            r=f.result(); pickle.dump(r,open('last/%d.pkl'%r[0],'wb')); print(r[0],'fifth weight from',r[1][max(r[1])][2],'entries',sum(map(len,r[3])),'%.0f s'%r[4],'%.0f'%(time.time()-t0),flush=True)
