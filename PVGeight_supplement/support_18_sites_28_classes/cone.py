# usage: cone.py n part parts limit : is Q in the cone of the matrices xx^T, x balanced?  If not, an integer matrix Y
# (on blocks) with x^T Y x <= 0 for every balanced x and <Y,Q> > 0 is found and checked in integers.
import sys,time,json,numpy as np
from fractions import Fraction
_a=sys.argv[:]; sys.argv=["x",_a[1]]; import lp_core as L; sys.argv=_a
from scipy.optimize import linprog
n=L.n; pt,pts,TL=int(_a[2]),int(_a[3]),float(_a[4]); t0=time.time()
def solve(P,Z,R):
    own,Q=L.mats(P,Z,R); K=len(P); X=L.cols(Z); m=(2*X-np.array(Z)).astype(np.int64)
    # drop vectors with m=0 (they give no condition on block sums); BQ times (n-2) is an integer matrix
    S=np.zeros((K,n)); S[own,np.arange(n)]=1; BQ=S@Q@S.T*(n-2); BI=np.rint(BQ).astype(np.int64); assert abs(BQ-BI).max()<1e-6
    iu=[(i,j) for i in range(K) for j in range(i,K)]; A=np.array([m[:,i]*m[:,j]*(1 if i==j else 2) for i,j in iu],np.int64).T
    A=np.unique(A[A.any(1)],axis=0); w=np.array([1 if i==j else 2 for i,j in iu],np.int64); c=np.array([BI[i,j] for i,j in iu],np.int64)*w
    act=np.random.default_rng(0).permutation(len(A))[:400]
    for it in range(200):       # cutting planes
        r=linprog(-c/ (n-2),A_ub=A[act],b_ub=np.zeros(len(act)),bounds=(-1,1),method="highs")
        if r.status!=0: return "err",None
        if -r.fun<1e-6: return "in",None
        v=A@r.x; bad=np.flatnonzero(v>1e-9)
        if not len(bad): break
        act=np.union1d(act,bad[np.argsort(-v[bad])[:300]])
    else: return "it",None
    y=r.x
    for D in (12,60,420,5040,10**5,10**6,10**8):
        # shift: x^T I x = n for balanced vectors and trace is n(7-e); subtract max violation
        Yi=np.rint(y*D).astype(np.int64); mx=int((A@Yi).max()); val=int(c@Yi)      # val/(n-2) = <Y,Q>
        # <Y - t I, .>: x gives <=0 when t = mx/n ; Q loses t*tr Q
        tr=Fraction(n)*(7-Fraction(4,n-2)); loss=Fraction(max(mx,0),n)*tr
        if Fraction(val,n-2)>loss: return "out",(D,Yi.tolist())
    return "round",None
if __name__=="__main__":
    order=np.random.default_rng(1).permutation(len(L.items))[pt::pts]; cnt={}; rest=[]; cert={}
    for c,o in enumerate(order):
        d,i,k=L.items[o]; r,Y=solve(*L.dec(k)); cnt[r]=cnt.get(r,0)+1
        if r=="out": cert[f"{d},{i}"]=Y
        else: rest.append((d,i,r))
        if time.time()-t0>TL: print("TIME",end=" "); break
    print("done",c+1,"of",len(order),cnt,"max D",max([v[0] for v in cert.values()],default=0),round(time.time()-t0,1),flush=True); json.dump(dict(rest=rest,cert=cert),open(f"cone_{n}_{pt}.json","w"))
