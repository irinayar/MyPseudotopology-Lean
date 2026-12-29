# the six-triple test: which of the listed matrices satisfy its hypotheses (integers only)
import json,sys,itertools,collections,time
import numpy as np
def matrix(row):
    d,p,z,E,Y=row; lab=[b for b,k in enumerate(z) for _ in range(k)]; J={frozenset(e) for e in E}
    c=[1 if p[lab[i]]=='A' else -1 for i in range(18)]
    s=[[0 if i==j else 1 if lab[i]==lab[j] else 0 if frozenset((lab[i],lab[j])) not in J else -c[i]*c[j] for j in range(18)] for i in range(18)]
    s=np.array(s); c=np.array(c); assert (s.sum(1)*2==-5-d*c).all()
    return c,s,28*np.eye(18,dtype=int)-1+np.eye(18,dtype=int)*0+np.outer(c,c)+4*s
# rules: inside a triple same part: s=1 (a equal) or 0 (a opposite); inside, other part: s=1.
# different triples: same part: s=0 (a equal) or -1 (a opposite); other part: s=0
def decompositions(c,s):
    out=set()
    def fill(sgn,i,v,inb):   # assign a_i=v and check against all assigned sites
        return all((s[i,j]==(1 if inb(i,j) else 0)) if c[i]!=c[j] else (s[i,j]==((1 if v==sgn[j] else 0) if inb(i,j) else (0 if v==sgn[j] else -1))) for j in sgn)
    def rec(tr,sgn):
        free=[i for i in range(18) if i not in sgn]
        if not free:
            a=np.array([sgn[i] for i in range(18)]); b=a*c
            if a.sum()==0==b.sum(): out.add((tuple(sorted(tr)),min(tuple(x*x[0]) for x in (a,b)),max(tuple(x*x[0]) for x in (a,b))))
            return
        i=free[0]
        for j,k in itertools.combinations(free[1:],2):
            T=(i,j,k); w={q:n for n,t in enumerate(tr+[T]) for q in t}; inb=lambda x,y:w[x]==w[y]
            for v in itertools.product((1,-1),repeat=3):
                g=dict(sgn); ok=True
                for q,x in zip(T,v):
                    if not fill(g,q,x,inb): ok=False; break
                    g[q]=x
                if ok: rec(tr+[T],g)
    rec([],{}); return out
X=np.array([[1 if i in t else -1 for i in range(18)] for t in map(set,itertools.combinations(range(18),9)) if 0 in t]); XX=None
tri=list(itertools.combinations(range(18),3)); prod={e:(X[:,e[0]]*X[:,e[1]]).astype(int) for e in itertools.combinations(range(18),2)}
def test(row):
    c,s,C=matrix(row); assert (np.diag(C)==28).all(); M=4*C-90*np.eye(18,dtype=int)+5   # 4Q
    D=decompositions(c,s); good=[]
    if not D: return 0,[]
    m2=np.full(len(X),99)            # 2*min B over all triples
    for i,j,k in tri: m2=np.minimum(m2,27+prod[i,j]*M[i,j]+prod[i,k]*M[i,k]+prod[j,k]*M[j,k])
    for tr,a,b in D:
        Pm=np.zeros((18,18),int)
        for t in tr:
            for i in t:
                for j in t: Pm[i,j]=1
        a=np.array(a); b=np.array(b); assert (C==24*np.eye(18,dtype=int)-2+4*Pm+np.outer(a,a)+np.outer(b,b)).all() and (a!=b).any()
        const=np.all([X[:,t[0]]==X[:,t[1]] for t in tr]+[X[:,t[0]]==X[:,t[2]] for t in tr],axis=0); assert const.sum()==10
        exc=(X==a).all(1)|(X==b).all(1); assert exc.sum()==2
        if (exc|(m2<=6)|(const&(m2<=10))).all(): good.append((tr,a.tolist(),b.tolist()))
    return len(D),good
if __name__=="__main__":
    F=sys.argv[1]; rows=json.load(open(F+'/structures_18.json')); left=json.load(open(F+'/left_after.json')); print(len(rows),len(left)); t=time.time()
    from multiprocessing import Pool
    with Pool(4) as p: R=p.map(test,[rows[i] for i in left])
    op=[i for i,r in zip(left,R) if not r[1]]; print('with decomposition',sum(r[0]>0 for r in R),'excluded',sum(bool(r[1]) for r in R),'open',len(op),sorted(collections.Counter(rows[i][0] for i in op).items()),round(time.time()-t))
    json.dump(op,open('open.json','w')); json.dump([[i,*r[1][0]] for i,r in zip(left,R) if r[1]],open('excluded.json','w')); print(op)
