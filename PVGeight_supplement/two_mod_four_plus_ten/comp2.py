# as comp.py, but every rejection is confirmed by an integer vector v with v^T Q v < 0 in exact arithmetic
import comp,numpy as np,sys,time
from fractions import Fraction as F
stat={"rej":0,"kept":0,"maxval":-1e9}
def exact(sz,col,H,n,x):   # x = integer value on each class
    m=len(sz);e=F(4,n-2);k=6-2*e
    s=sum(sz[i]*x[i] for i in range(m)); c=sum(col[i]*sz[i]*x[i] for i in range(m)); q=sum(sz[i]*x[i]**2 for i in range(m))
    u=sum(sz[i]*(sz[i]-1)*x[i]**2 for i in range(m))+2*sum(sz[i]*sz[j]*x[i]*x[j] for i in range(m) for j in range(i) if H[i][j])
    return k*q+c*c-(1-e)*s*s+4*u
memo={}
def minev(sz,col,H,n):
    key=(tuple(sz),tuple(col),tuple(tuple(int(z) for z in r) for r in H),n)
    if key in memo: return memo[key]
    e=4/(n-2);k=6-2*e;s=np.sqrt(np.array(sz,float));c=np.array(col);m=len(sz)
    w,V=np.linalg.eigh((k-4)*np.eye(m)+np.outer(s,s)*(np.outer(c,c)-(1-e)+4*np.eye(m)+4*np.array(H)))
    r=1.0; stat["kept"]+=1
    if w[0]<1e-3:
        v=V[:,0]/s
        for sc in (10,1000,10**6):
            x=[int(round(t*sc/abs(v).max())) for t in v]; val=exact(sz,col,H,n,x)
            if val<0: r=-1.0; stat["rej"]+=1; stat["kept"]-=1; break
    memo[key]=r; return r
comp.minev=minev
if __name__=="__main__":
    n=int(sys.argv[1]); lim=float(sys.argv[2]); src=open("comp.py").read().replace(">25: raise",">%f: raise"%lim); ns={"__name__":"x"}; exec(src,ns); ns["minev"]=minev
    t=time.time(); o=ns["full"](n); print("n",n,"structures",len(o),stat["rej"],"exact rejections","equal invariants but different graphs:",ns["coll"][0],round(time.time()-t,1),"s",flush=True)
