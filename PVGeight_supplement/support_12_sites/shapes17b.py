"""Shapes of the neighbour graph of a 17-pattern boundary law on 12 sites (unit of mass 1/44).
p_x + (1/6) sum_y w(x,y) p_y = 3, w=1 at inner product 4,-8, w=3 at 8,-12.  d(x)=sum_y w(x,y).
Total of (d-1)p over the patterns with d>=1 is 3i-2, i = number with d=0.
Component other than one weight-1 edge = core (vertices with d>=2, connected) + leaves (d=1).
Cores have at most 6 vertices, and with 6 exactly three have d<=5 (hand bound).  Usage: gen | run part parts | solve parts"""
import itertools, sys, time, pickle
from fractions import Fraction as F
import numpy as np
t0=time.time(); VM=15; EM=7; mode=sys.argv[1]; lowv=np.array([0,0,2,3,3,2]+[0]*60)
def gen():
    cur=[np.zeros((1,1),int)]; allc=list(cur)
    for b in range(2,7):
        ext=np.array(list(itertools.product((0,1,3),repeat=b-1)))[1:]; P=np.array(cur); L=np.zeros((len(P)*len(ext),b,b),int)
        L[:,:-1,:-1]=np.repeat(P,len(ext),0); v=np.tile(ext,(len(P),1)); L[:,-1,:-1]=v; L[:,:-1,-1]=v
        if b==6: s=L.sum(2); L=L[(np.sort(s,1)[:,2]<=5)]
        iu=np.triu_indices(b,1); pw=4**np.arange(len(iu[0]),dtype=np.int64); best=None
        for q in itertools.permutations(range(b)):
            q=np.array(q); code=L[:,q[iu[0]],q[iu[1]]]@pw; best=code if best is None else np.minimum(best,code)
        _,ix=np.unique(best,return_index=True); cur=[L[j] for j in ix]; allc+=cur; print(b,len(cur),f"{time.time()-t0:.0f}s",flush=True)
    pickle.dump(allc,open("cores.pkl","wb"))
def reduce(W,a):            # exact row reduction; returns (rank, consistent, particular solution)
    b=len(a); M=[[F(int(W[i][j]),6)+(1-F(int(a[i]),36) if i==j else 0) for j in range(b)]+[3*(1-F(int(a[i]),6))] for i in range(b)]; r=0; piv=[]
    for c in range(b):
        q=next((x for x in range(r,b) if M[x][c]!=0),None)
        if q is None: continue
        M[r],M[q]=M[q],M[r]; f=M[r][c]; M[r]=[x/f for x in M[r]]
        for x in range(b):
            if x!=r and M[x][c]!=0: f=M[x][c]; M[x]=[u-f*v for u,v in zip(M[x],M[r])]
        piv.append(c); r+=1
    if any(M[x][b]!=0 for x in range(r,b)): return r,False,None
    p=[F(0)]*b
    for x,c in enumerate(piv): p[c]=M[x][b]
    return r,True,p
if mode=="gen": gen()
if mode=="run":
    from scipy.optimize import linprog
    part,parts=int(sys.argv[2]),int(sys.argv[3]); out=[]; st=dict(cores=0,tried=0,singular=0,sing_inconsistent=0,sing_excess=0,sing_nopositive=0)
    LV={b:np.array([a for a in itertools.product(range(6),repeat=b) if sum(a)+b<=VM]) for b in range(1,7)}
    for W in pickle.load(open("cores.pkl","rb"))[part::parts]:
        b=len(W); s=W.sum(1); lv=LV[b]; st["cores"]+=1; d=lv+s; ok=(d>=2).all(1)&(lowv[d].sum(1)<=EM)
        if b==6: ok&=(d<=5).sum(1)==3
        if not ok.any(): continue
        a=lv[ok]; dd=d[ok]; st["tried"]+=len(a); M=np.repeat(W[None]/6.0,len(a),0); M[:,range(b),range(b)]+=1-a/36
        bad=abs(np.linalg.det(M))<1e-7
        for t in a[bad]:
            st["singular"]+=1; r,c,p=reduce(W,t)
            if not c: st["sing_inconsistent"]+=1; continue
            n=b+int(t.sum()); e=sum((int(s[j]+t[j])-1)*p[j] for j in range(b))
            if e>EM or e<=0: st["sing_excess"]+=1; continue
            if r<b:
                A=W/6.0+np.diag(1-t/36); z=linprog([0]*b+[-1],A_ub=np.hstack([-np.eye(b),np.ones((b,1))]),b_ub=np.zeros(b),A_eq=np.hstack([A,np.zeros((b,1))]),b_eq=3*(1-t/6),bounds=[(None,None)]*b+[(None,1)],method="highs")
                if z.status==0 and -z.fun<=1e-9: st["sing_nopositive"]+=1; continue
                out.append((n,e,W.tolist(),t.tolist(),None))
            elif min(p)>0: out.append((n,e,W.tolist(),t.tolist(),p))
        a=a[~bad]; M=M[~bad]; dd=dd[~bad]
        if not len(a): continue
        p=np.linalg.solve(M,(3*(1-a/6))[...,None])[...,0]; e=((dd-1)*p).sum(1); g=(p>-1e-6).all(1)&(e<=EM+1e-5)
        for t in a[g]:
            r,c,q=reduce(W,t); assert r==b
            if min(q)<=0: continue
            e=sum((int(s[j]+t[j])-1)*q[j] for j in range(b))
            if e<=EM: out.append((b+int(t.sum()),e,W.tolist(),t.tolist(),q))
    pickle.dump(out,open(f"comp_{part}.pkl","wb")); print(part,st,len(out),f"{time.time()-t0:.0f}s")
if mode=="solve":
    R={}
    for q in range(int(sys.argv[2])):
        for r in pickle.load(open(f"comp_{q}.pkl","rb")): R.setdefault(str(r),r)
    R=sorted(R.values(),key=lambda r:(r[1],r[0])); print("components",len(R),"by core size",{b:sum(len(r[3])==b for r in R) for b in range(1,7)},"singular",sum(r[4] is None for r in R))
    for r in R[:12]: print("  ",r[0],r[1],round(float(r[1]),4),r[2],r[3],r[4] and [str(x) for x in r[4]])
    for r in R: assert r[4] is None or 7*sum([*r[4]]+[3-r[4][j]/6 for j in range(len(r[3])) for _ in range(r[3][j])])==18*r[0]-r[1]
    for i,E in ((1,1),(2,4),(3,7)):
        V=17-i; found=[]
        def rec(j,n,e,ch):
            if e==E and (V-n)%2==0: found.append(ch)
            for k in range(j,len(R)):
                if e+R[k][1]>E: break
                if n+R[k][0]<=V: rec(k,n+R[k][0],e+R[k][1],ch+[k])
        rec(0,0,F(0),[]); print("i",i,"solutions",len(found))
        for ch in found[:60]: print("   ",[(R[k][0],str(R[k][1]),R[k][2],R[k][3],R[k][4] and [str(x) for x in R[k][4]]) for k in ch])
        pickle.dump([[R[k] for k in ch] for ch in found],open(f"sol{i}.pkl","wb"))
