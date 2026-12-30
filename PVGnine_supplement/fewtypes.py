"""All types of r balanced patterns on 18 sites with pairwise products -2, up to permutations of the patterns and of the sites
and up to a common sign.  A type is stored as a table: column -> number of the sites with this column.  Usage: fewtypes.py 7
Control: the number of ordered r-tuples is counted in two ways, from the orders of the automorphism groups of the types with r
patterns, and from the types with r-1 patterns with a direct count of the possible next patterns."""
import itertools,sys,time,pickle
from math import factorial as f
import numpy as np
from collections import Counter,defaultdict
def extend(C):
    "C: dict column tuple->count; choose number of +1 in each cell; row balanced, product -2 with each previous row"
    cells=list(C.items()); r=len(cells[0][0]); out=[]
    # need: sum k = 9 ; for each row i: among cells with +1 at i (9 columns) number of new + is 4 (product -2: agreements 8: ++ a, -- b, a=b=4)
    suf=[[0]*r for _ in range(len(cells)+1)]
    for t in range(len(cells)-1,-1,-1):
        c,n=cells[t]; suf[t]=[suf[t+1][i]+(n if c[i]==1 else 0) for i in range(r)]
    sufn=[0]*(len(cells)+1)
    for t in range(len(cells)-1,-1,-1): sufn[t]=sufn[t+1]+cells[t][1]
    def rec(t,need,tot,ch):
        if tot<0 or tot>sufn[t] or any(x<0 or x>y for x,y in zip(need,suf[t])): return
        if t==len(cells): out.append(ch); return
        c,n=cells[t]
        for k in range(n+1): rec(t+1,[x-(k if c[i]==1 else 0) for i,x in enumerate(need)],tot-k,ch+[k])
    rec(0,[4]*r,9,[])
    for ch in out:
        D={}
        for (c,n),k in zip(cells,ch):
            if k: D[c+(1,)]=k
            if n-k: D[c+(-1,)]=n-k
        yield D
def canon(D):
    "canonical form: refine rows by invariants, then all orders inside the refined cells with branch and bound on the sorted columns"
    r=len(next(iter(D))); best=None
    for sg in (1,-1):
        L=[(tuple(sg*x for x in c),n) for c,n in D.items()]
        # row colour by individual invariants
        w=[Counter() for _ in range(r)]
        for c,n in L:
            s=sum(c)
            for i in range(r): w[i][(c[i],s)]+=n
        col=[tuple(sorted(x.items())) for x in w]
        for _ in range(2):
            z=[Counter() for _ in range(r)]
            for c,n in L:
                g={}
                k=tuple(sorted((col[i],c[i]) for i in range(r)))
                for i in range(r): z[i][(c[i],hash(k))]+=n
            h=[(col[i],tuple(sorted(z[i].items()))) for i in range(r)]; o={v:t for t,v in enumerate(sorted(set(h)))}; col=[o[v] for v in h]
        cls=defaultdict(list)
        for i in range(r): cls[col[i]].append(i)
        head=(tuple(len(cls[k]) for k in sorted(cls)),)
        for ps in itertools.product(*[itertools.permutations(cls[k]) for k in sorted(cls)]):
            p=[i for q in ps for i in q]; f=(head,tuple(sorted((tuple(c[i] for i in p),n) for c,n in L)))
            if best is None or f<best: best=f
    return best
def orbit(D):
    "number of ordered tuples of the type: 18! r! 2 / number of automorphisms"
    r=len(next(iter(D))); n=0
    for sg in (1,-1):
        E={tuple(sg*x for x in c):k for c,k in D.items()}
        pre=[Counter() for _ in range(r+1)]
        for c,k in D.items():
            for j in range(r+1): pre[j][c[:j]]+=k
        st=[()]
        while st:
            p=st.pop(); w=Counter()
            for c,k in E.items(): w[tuple(c[i] for i in p)]+=k
            if w!=pre[len(p)]: continue
            if len(p)==r: n+=1
            else: st+=[p+(i,) for i in range(r) if i not in p]
    for k in D.values(): n*=f(k)
    assert 2*f(18)*f(r)%n==0
    return 2*f(18)*f(r)//n
B=np.array([[1 if i in s else -1 for i in range(18)] for s in map(set,itertools.combinations(range(18),9))],dtype=np.int64)
def following(D):
    X=np.array([c for c,n in D.items() for _ in range(n)]).T
    return int((B@X.T==-2).all(1).sum())
if __name__=='__main__':
    L=[{(1,):9,(-1,):9}]; t0=time.time(); assert orbit(L[0])==len(B)==48620
    for r in range(2,int(sys.argv[1])+1):
        T={}; want=sum(orbit(D)*following(D) for D in L)
        for D in L:
            for E in extend(D): T.setdefault(canon(E),E)
        L=list(T.values()); have=sum(map(orbit,L)); assert have==want
        print(r,'patterns:',len(L),'types,',have,'ordered tuples, both counts agree',round(time.time()-t0),'s',flush=True)
        pickle.dump([list(D.items()) for D in L],open(f'types{r}.pkl','wb'))
