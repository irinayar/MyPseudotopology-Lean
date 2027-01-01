# Laws with exactly 30 classes on 18 sites and a symmetry sigma that exchanges exactly c pairs of sites: the lists of the types of the orbits.
#   python swaps4_lists.py c PROCESSES        (c=4 for the article, c=3 as a control)     writes swaps4_lists_c.json
# An orbit {x, sigma x} has the type s, s_i = (x_i-x_i')/2 in {0,1,-1}, up to sign.  Unknowns: M_t = sum of v over the orbits of the type t, v = probability of ONE class in the unit 1/170.
# Equations: sum M_t t_i^2 = 45, sum M_t t_i t_j = 0.  For an orbit of the type t the sum of v(W(x,z)+W(x,sigma z)) is at most 80; the sum of this over the orbits of one type gives an inequality.
# If v orbits are fixed so far, N = their number: the other orbits have own*v <= 80 each, there are at most 15-N of them, and the fixed classes have probabilities at most 8.
# Every excluded list has integer multipliers that are tested with integers.  Lists are kept only if no renaming of the sites gives a greater list.  Needs numpy and scipy.
import os; os.environ['OPENBLAS_NUM_THREADS']='1'
import itertools,sys,numpy as np,time,pickle
from scipy.optimize import linprog
from multiprocessing import Pool
c=int(sys.argv[1]); NP=int(sys.argv[2])
T=sorted({max(s,tuple(-a for a in s)) for s in itertools.product((0,1,-1),repeat=c) if any(s)},key=lambda s:(-sum(map(abs,s)),s)); n=len(T); sz=[sum(map(abs,s)) for s in T]; A=np.array(T); D=abs(A@A.T)
def wm(p): return min((a*a-4+(a-4*p)**2-4)//32 for a in range(-38,39) if a%4==2)
tab=np.array([wm(p) for p in range(c+1)]); w=tab[D].astype(np.int64); own=np.array([10+((18-4*z)**2-4)//32 for z in sz],dtype=np.int64)
E=np.array([abs(A[:,i]) for i in range(c)]+[A[:,i]*A[:,j] for i,j in itertools.combinations(range(c),2)],dtype=np.int64); e=np.array([45]*c+[0]*(len(E)-c),dtype=np.int64)
idx={t:i for i,t in enumerate(T)}
def act(pm,sg):
    o=[]
    for s in T:
        t=tuple(sg[i]*s[pm[i]] for i in range(c)); o.append(idx[max(t,tuple(-a for a in t))])
    return o
SYM=np.array(sorted({tuple(act(pm,(1,)+sg)) for pm in itertools.permutations(range(c)) for sg in itertools.product((1,-1),repeat=c-1)}))
ends=[sum(z>=y for z in sz) for y in range(c,0,-1)]; BIG=45
I0=np.eye(60)
def ok(v,more=False):
    """more: the last number is a lower bound"""
    q=len(v); N=sum(v); U=[];u=[]
    for i,a in enumerate(v):
        if a:
            if more and i==q-1: a=15-N+a
            r=a*w[i]; r[i]+=own[i]-w[i,i]; U.append(r);u.append(80*a)
    r=own.copy(); r[:q]=0; U.append(r);u.append(80*(15-N)); U.append(r-10);u.append(350-80*N); U.append(np.ones(n,dtype=np.int64));u.append(85)
    col=[i for i in range(n) if i>=q or v[i]]; M=np.vstack([U,E])[:,col]; b=np.concatenate([np.array(u,dtype=np.int64),e]); a,m=len(U),len(b)
    I=I0[:m,:m]; x=linprog(np.concatenate([np.zeros(len(col)+a),np.ones(2*m)]),A_eq=np.hstack([M,I[:,:a],I,-I]),b_eq=b,bounds=[(0,BIG)]*len(col)+[(0,None)]*(a+2*m),method='highs')
    assert x.status==0
    if x.fun<1e-7: return True
    y=-x.eqlin.marginals; y=np.rint(y/np.abs(y).max()*2**24).astype(np.int64); y[:a]=np.maximum(y[:a],0)
    if int(np.minimum(y@M,0).sum())*BIG-int(y@b)>0: return False
    return True      # no certificate: keep the list
def children(v):
    N=sum(v); o=[]
    for a in range(0,16-N):
        if a and not ok(v+[a],True): break
        if ok(v+[a]): o.append(v+[a])
    return o
def canon(v):
    """False if a renaming of the sites gives a greater list, as far as the numbers are known"""
    q=len(v); vv=np.full(n,-1); vv[:q]=v; X=vv[SYM]; d=X-vv; nz=(d!=0)|(X<0)|(vv<0); nz[:,n-1]=True; f=nz.argmax(1); r=np.arange(len(f))
    return not ((d[r,f]>0)&(X[r,f]>=0)&(vv[f]>=0)).any()
def rec(v,stop,out):
    if not canon(v): return
    if len(v)==stop: out.append(v); return
    for x in children(v): rec(x,stop,out)
def job(a):
    v,stop=a; o=[]; t=time.time(); rec(v,stop,o); return v,o,time.time()-t
if __name__=='__main__':
    import json
    t0=time.time(); P=Pool(NP); L=[[]]; stops=sorted({3,5,ends[0],n}|set(range(ends[0]+2,n,2)))
    print('types',n,'renamings',len(SYM),flush=True)
    for s in stops:
        N=[]
        for v,o,t in P.imap_unordered(job,[(v,s) for v in L],chunksize=1+len(L)//400): N+=o
        L=sorted(N); print('types',s,'lists',len(L),'seconds',round(time.time()-t0),flush=True)
    L.sort(key=lambda v:(sum(v),v)); json.dump([[''.join('0+-'[a] for a in T[i]) for i in range(n) for _ in range(v[i])] for v in L],open(f'swaps4_lists_{c}.json','w'))
    print('numbers of orbits',{k:sum(sum(v)==k for v in L) for k in sorted({sum(v) for v in L})})
