# usage: heavy.py part parts mode(57|all) maxnodes ; mixed 0/1 relaxation with exact Farkas checks
import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
import json,sys,itertools,time
import numpy as np
from scipy.optimize import linprog
D=json.load(open("structures_18.json")); n=18
IDX=[5,7,129,136,144,150,178,214,298,308,342,468,478,563,572,701,709,740,743,779,781,795,797,799,801,835,836,837,858,872,1012,1015,1027,1066,1076,1095,1206,1208,1217,1290,1576,1589,1595,1600,1603,1604,1611,1613,1623,1625,2217,2457,3325,3398,3426,3538,3549]
X=np.array([[1]+[1 if i in s else -1 for i in range(1,n)] for s in map(set,itertools.combinations(range(1,n),8))],dtype=np.int64); assert X.shape==(24310,18) and (X.sum(1)==0).all()
def build(r):
    lab=[b for b,k in enumerate(r[2]) for _ in range(k)]; assert len(lab)==n
    E={tuple(sorted(e)) for e in r[3]}; c=np.array([1 if r[1][b]=='A' else -1 for b in lab]); S=np.zeros((n,n),dtype=np.int64)
    for i in range(n):
        for j in range(n):
            if i!=j:
                a,b=lab[i],lab[j]
                S[i,j]=1 if a==b else (0 if tuple(sorted((a,b))) not in E else (-1 if r[1][a]==r[1][b] else 1))
    C=28*np.eye(n,dtype=np.int64)-1+np.outer(c,c)+4*S; assert (C.sum(1)==0).all() and (np.diag(C)==28).all()
    return C
def solve(r,maxn,CM=None,cert=None):
    if CM: C,M=CM
    else: C=build(r); M=4*C-90*np.eye(n,dtype=np.int64)+5
    stats=[0,0]
    T=[]; B2=[]; N4=[]; TR=[]; tag=[]; cap=np.full(len(X),16,dtype=np.int64)
    for i,j,k in itertools.combinations(range(n),3):
        for a in(1,-1):
            for b in(1,-1):
                m=(X[:,i]*X[:,j]==a)&(X[:,i]*X[:,k]==b); v=27+a*M[i,j]+b*M[i,k]+a*b*M[j,k]; w=28+a*C[i,j]+b*C[i,k]+a*b*C[j,k]
                if w<0 or v<0: return "bad triple",stats,0
                T.append(m); TR.append([i,j,k,a,b]); B2.append(int(v)); N4.append(int(w)); cap[m]=np.minimum(cap[m],v)
    U2=cap-6; H=np.where(U2>0)[0]; h=len(H); u2=[int(a) for a in U2[H]]; XH=X[H]   # u=u2/2
    yCy=np.einsum('ij,jk,ik->i',X,C,X); W=((X@XH.T)**2-4)//32; t32=yCy-432; tH=t32[H]; p32=2*np.einsum('ij,jk,ik->i',X,M,X)-216; pH=p32[H]
    if CM is None: assert (p32==8*t32).all()
    lw32=p32-3*(t32+320)
    A=[];b=[];seen=set()
    def add(row,rhs,tg):
        row=[int(a) for a in row]; rhs=int(rhs); k=(tuple(row),rhs)
        if k in seen: return False
        seen.add(k); A.append(row); b.append(rhs); tag.append(tg); return True
    # variables: f=2e (0..u2), z in [0,1]; rows  a.(f,z)<=b, integers
    for i in range(h):
        row=[0]*(2*h); row[i]=1; row[h+i]=-u2[i]; add(row,0,["ez",i])
    best_lo={};best_up={};best_ct={}
    tl={};tu={};tc={}
    for m,v,w,tt in zip(T,B2,N4,TR):
        s=tuple(int(a) for a in m[H])
        if 2*v-3*w>best_lo.get(s,-10**9): tl[s]=tt
        if v<best_up.get(s,10**9): tu[s]=tt
        if w<best_ct.get(s,10**9): tc[s]=tt
        # B-3N<=sum e : 2v-3w <= 4 sum e =2 sum f (B=v/2,N=w/4)
        best_lo[s]=max(best_lo.get(s,-10**9),2*v-3*w); best_up[s]=min(best_up.get(s,10**9),v); best_ct[s]=min(best_ct.get(s,10**9),w)
    for s,v in best_lo.items():
        if v>0: add([-2*a for a in s]+[0]*h,-v,["lo"]+tl[s])
    for s,v in best_up.items(): add([a for a in s]+[6*a for a in s],v,["up"]+tu[s])          # sum(3z+e)<=B ; times 2
    for s,v in best_ct.items(): add([0]*h+[4*a for a in s],v,["ct"]+tc[s])
    def lower(f):  # sum W e >= 5t-30 ; times 32: 16 W f >= 5 t32 - 960
        return lw32-16*(W@f)
    P0=C; P1=2*M; P2=3*C-2*M; WH=W[H]
    def lp(lo,hi,extra):
        AA=np.array(A+[e[0] for e in extra],dtype=float).reshape(-1,2*h); bb=np.array(b+[e[1] for e in extra],dtype=float)
        nr=np.abs(AA).max(1); nr[nr==0]=1
        G=np.hstack([AA/nr[:,None],-np.ones((len(AA),1))]); 
        q=linprog([0]*(2*h)+[1],A_ub=G,b_ub=bb/nr,bounds=[(0,u) for u in u2]+list(zip(lo,hi))+[(0,None)],method="highs")
        assert q.status==0,q.message
        if q.fun>1e-6:
          for sc in (2**30,2**44,2**60):
            lam=[max(0,int(round(-m/k*sc))) for m,k in zip(q.ineqlin.marginals,nr)]
            R=A+[e[0] for e in extra]; bbb=b+[e[1] for e in extra]
            nz=[i for i,l in enumerate(lam) if l]; rhs=sum(lam[i]*bbb[i] for i in nz); g=[sum(lam[i]*R[i][k] for i in nz) for k in range(2*h)]
            L=[0]*h+list(lo); HH=u2+list(hi); mn=sum(min(g[k]*L[k],g[k]*HH[k]) for k in range(2*h))
            if mn>rhs:
                if cert is not None: tt=tag+[e[2] for e in extra]; cert.append([list(lo),list(hi),[[lam[i],tt[i]] for i in nz]])
                return None
        return q.x[:2*h],q.fun
    def psd(P,w,sg):   # P + sg*sum w x x^T >=0 ; return integer directions
        ev,V=np.linalg.eigh(P+sg*(XH.T*w)@XH); return [np.rint(V[:,k]*1000).astype(np.int64) for k in range(2) if ev[k]<-1e-4]
    st=[([0]*h,[1]*h)]
    if h==0:
        ok=(lower(np.zeros(0)).max()>0) or np.linalg.eigvalsh(P2)[0]<-1e-6
        return ("excluded0" if ok else "open"),stats,h
    while st:
        lo,hi=st.pop(); stats[0]+=1
        if stats[0]>maxn: return "limit",stats,h
        extra=[]
        for i in range(h):
            if lo[i]==1:
                row=[0]*(2*h); row2=[0]*(2*h)
                for k in range(h):
                    if k!=i: row[k]=16*int(WH[i,k]); row[h+k]=96*int(WH[i,k]); row2[h+k]=32*int(WH[i,k])
                row[i]=160; extra+= [(row,int(pH[i]-960),["w1",i]),(row2,int(tH[i]),["w0",i])]   # 10e+sum W(3z+e)<=8t-30 ; sum W z<=t
        rd=0
        while True:
            rd+=1
            stats[1]+=1; q=lp(lo,hi,extra)
            if q is None: break
            v,_=q; f=v[:h]; z=v[h:]; new=0
            lw=lower(f); 
            for y in np.argsort(-lw)[:4]:
                if lw[y]>1e-3: new+=add([-16*int(a) for a in W[y]]+[0]*h,-int(lw32[y]),["y",int(y)])
            for d in psd(P0,z,-1):
                s=(XH@d)**2; new+=add([0]*h+list(s),d@P0@d,["C"]+[int(a) for a in d])
            for d in psd(P1,3*z+f/2,-1):
                s=(XH@d)**2; new+=add(list(s)+list(6*s),2*(d@P1@d),["M"]+[int(a) for a in d])
            for d in psd(P2,f/2,1):
                s=(XH@d)**2; new+=add(list(-s)+[0]*h,2*(d@P2@d),["R"]+[int(a) for a in d])
            free=[i for i in range(h) if lo[i]!=hi[i]]
            if new and rd<(12 if free else 150): continue
            if _>1e-6: return "numerics",stats,h
            und=[i for i in range(h) if lo[i]!=hi[i] and z[i]>1e-6]
            fr=[i for i in und if z[i]<1-1e-6]
            if not fr:
                fr=[i for i in und if 160*f[i]+sum(WH[i,k]*(16*f[k]+96*z[k]) for k in range(h) if k!=i)>pH[i]-960+1e-4 or sum(32*WH[i,k]*z[k] for k in range(h) if k!=i)>tH[i]+1e-4]
            if not fr and new: fr=free
            if not fr: return ("limit" if new else "open"),stats,h
            i=max(fr,key=lambda i:(min(z[i],1-z[i]),z[i])); a=hi[:];a[i]=0; c=lo[:];c[i]=1; st+=[(lo,a),(c,hi)]; break
    return "excluded",stats,h
if __name__=="__main__":
    p,P,mode,mx=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4])
    L=IDX if mode=="57" else json.load(open(mode)); t0=time.time()
    for i in L[p::P]:
        t=time.time(); ce=[]; a,s,h=solve(D[i],mx,None,ce)
        if a=="excluded": json.dump([i,ce],open(f"cert/{i}.json","w"))
        print(i,D[i][0],a,s[0],s[1],h,round(time.time()-t,2),flush=True)
