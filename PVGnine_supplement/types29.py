"""The completions up to permutations of the sites, permutations of the patterns and a common sign.  The canonical form is itself one of these images of the
set (found by refinement and individualisation), so two sets with the same form are equivalent."""
import numpy as np
from collections import Counter
def canon(K,w):
    best=None
    for s in (1,-1):
        M=K*s; seen=[None]
        def refine(r,c):
            while True:
                a=[(r[x],tuple(sorted((c[y],int(M[x,y])) for y in range(18)))) for x in range(len(M))]; d={v:i for i,v in enumerate(sorted(set(a)))}; r2=[d[v] for v in a]
                b=[(c[y],tuple(sorted((r2[x],int(M[x,y])) for x in range(len(M))))) for y in range(18)]; d={v:i for i,v in enumerate(sorted(set(b)))}; c2=[d[v] for v in b]
                if len(set(r2))==len(set(r)) and len(set(c2))==len(set(c)) : return r2,c2
                r,c=r2,c2
        def go(r,c):
            nonlocal best
            r,c=refine(r,c); n=Counter(c); t=[v for v in sorted(n) if n[v]>1]
            if not t:
                o=np.argsort(c); L=sorted((int(w[x]),)+tuple(M[x,o].tolist()) for x in range(len(M))); L=tuple(L)
                if best is None or L<best: best=L
                return
            v=t[0]
            for y in [y for y in range(18) if c[y]==v]:
                c2=[2*a for a in c]; c2[y]-=1; go(r,c2)
        go([int(a) for a in w],[0]*18)
    return best
def job(a): return Counter(canon(np.array(K),np.array(w)) for K,w in a)
def types(L,procs):
    """L: list of (patterns, doubled weights)"""
    from multiprocessing import Pool; T=Counter()
    with Pool(procs) as p:
        for o in p.imap(job,[L[t:t+100] for t in range(0,len(L),100)]): T.update(o)
    return T
if __name__=='__main__':
    import sys,time,json,pickle; import classes12 as cs; t0=time.time(); S=json.load(open('sets12.json')); L=[]
    for k,o in pickle.load(open('second.pkl','rb')):
        i,c,v=S[k]; X=cs.pat(cs.A[i],c); L+=[(np.vstack([X,Y]).tolist(),v+w.tolist()) for l,m,n,q in o for Y,w in q]
    T=types(L,int(sys.argv[1])); print('completions',len(L),'types',len(T),'patterns',Counter(len(t) for t in T),'completions with this number',Counter(len(w) for K,w in L),'%.0f s'%(time.time()-t0)); pickle.dump(sorted(T),open('types2.pkl','wb'))
