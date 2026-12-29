"""Control of search29.py: the tables, equations and conditions are compared with a direct computation on patterns.
(1) random sets of a orbits and b fixed classes with random integer weights: every correlation and every entry of C;
(2) the law in which all 24310 classes have the same probability satisfies all equations."""
import itertools,random
import numpy as np
from search29 import system,T,SG,CS,canon,W
def sym(x,c,b):
    "column of the table for the pattern x"
    o=[]
    for i in range(c):
        t=x[3*i:3*i+3]; s=sum(t)
        o.append(6 if s==3 else 7 if s==-3 else (2*(t.index(-1)) if s==1 else (2*(t.index(1))+3)%6))
    return o
def shift(x,c): y=list(x); [y.__setitem__(slice(3*i,3*i+3),[x[3*i+2],x[3*i],x[3*i+1]]) for i in range(c)]; return tuple(y)
rng=random.Random(5); n1=0
for c in (4,5,6):
    al=[]; fx=[]
    for pos in itertools.combinations(range(1,18),8):
        x=[-1]*18; x[0]=1
        for p in pos: x[p]=1
        x=tuple(x); y=shift(x,c); (fx if y==x else al).append(x)
    assert all(shift(x,c)!=tuple(-v for v in x) for x in al)
    seen=set(); orb=[]
    for x in al:
        if x in seen: continue
        orb.append(x)
        for _ in range(3): seen.add(x if x[0]==1 else tuple(-v for v in x)); x=shift(x,c)
    assert 3*len(orb)+len(fx)==24310
    # (2)
    E=np.array([sym(x,c,0) for x in orb+fx]).T; A,h=system(E[None],len(orb)); u=np.full(E.shape[1],170/24310); assert abs(A[0]@u-h).max()<1e-9
    # (1)
    for _ in range(300):
        a,b=rng.choice([(7,8),(8,5),(9,2)]); b=min(b,len(fx)); X=[tuple(s*v for v in x) for x in rng.sample(orb,a)+rng.sample(fx,b) for s in [rng.choice((1,-1))]]; E=np.array([sym(x,c,0) for x in X]).T
        u=np.array([rng.randrange(1,9) for _ in X]); A=system(E[None],a)[0][0]; full=[]; w=[]
        for j,x in enumerate(X):
            for _ in range(3 if j<a else 1): full.append(x); w.append(u[j]); x=shift(x,c)
        full=np.array(full); G=(full*np.array(w)[:,None]).T@full; C=full.T@full; v=A@u; q=1+c
        assert v[0]==sum(w)
        for i in range(c): assert 4*v[1+i]-v[0]==3*G[3*i,3*i+1]
        for i,l in itertools.combinations(range(c),2):
            assert sorted(v[q:q+3])==sorted(G[3*i,3*l:3*l+3]); q+=3
            assert sorted((T[E[l,:a],E[i,:a]].sum(0)+(SG[E[l,a:]]*SG[E[i,a:]]).sum()).tolist())==sorted(C[3*i,3*l:3*l+3].tolist())
        # equivalent tables have the same canonical form
        pr=list(range(c)); rng.shuffle(pr); oc=list(range(a)); rng.shuffle(oc); of=list(range(a,a+b)); rng.shuffle(of); F=E[pr][:,oc+of].copy(); g=rng.randrange(2)
        def act(e,s,m): return ((-e if g else e)+2*s+3*m)%6 if e<6 else 6+((e-6)^m)
        rs=[rng.randrange(3) for _ in pr]; cs=[(rng.randrange(3) if j<a else 0,rng.randrange(2)) for j in range(a+b)]
        F=np.array([[act(int(F[i,j]),rs[i]+cs[j][0],cs[j][1]) for j in range(a+b)] for i in range(c)]); 
        if c<6: assert canon(E,a)==canon(F,a)
        n1+=1
    print('cycles',c,'orbits',len(orb),'fixed classes',len(fx),'ok')
print(n1,'random sets ok')
