"""Random search for block matrices (annealing); every solution found must be in the list of tenmore.py.
usage: python tenmore_random.py n list.json processes seconds"""
import sys,json,time,math,os
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np
from multiprocessing import Pool
from fractions import Fraction as Fr
from blocks import canon
def psd_exact(n,s,c,G):
    e=Fr(4,n-2); m=len(s)
    A=[[s[a]*s[b]*(e+c[a]*c[b]-4*c[a]*c[b]*G[a][b]) if a!=b else s[a]*s[a]*(5+e)+s[a]*(2-2*e) for b in range(m)] for a in range(m)]
    for i in range(m):
        if A[i][i]<0: return False
        if A[i][i]==0:
            if any(A[i][j]!=0 for j in range(i,m)): return False
            continue
        for r in range(i+1,m):
            z=A[r][i]/A[i][i]
            if z: A[r]=[x-z*y for x,y in zip(A[r],A[i])]
    return True
def energy(n,d,s,c,G):
    e=4/(n-2); cc=np.outer(c,c); K=np.outer(s,s); Q=K*(e+cc-4*cc*G); Q[np.diag_indices(len(s))]=s*s*(5+e)+s*(2-2*e)
    v=(cc*G)@s-s-(3+d*c)/2; D=1/np.sqrt(s); w=np.linalg.eigvalsh(D[:,None]*Q*D); tri=((G@G)*G).sum()/6
    return 0.5*abs(v).sum()+1.0*tri-0.6*w[w<-1e-9].sum()
def run(a):
    n,seed,T=a; rng=np.random.default_rng(seed); t0=time.time(); F={}; starts=0
    while time.time()-t0<T:
        starts+=1; d=int(rng.choice(np.arange(1,n//2+1,2))); s=[];c=[]; mx=int(rng.integers(1,7))
        for side,N in ((1,n//2+d),(-1,n//2-d)):
            while N: k=min(N,int(rng.integers(1,mx+1))); s.append(k); c.append(side); N-=k
        s=np.array(s,float); c=np.array(c,float); m=len(s); G=np.zeros((m,m)); E=energy(n,d,s,c,G); steps=12000
        for it in range(steps):
            tp=2.0*(0.08/2.0)**(it/steps); u=rng.random(); s2,c2,G2=s,c,G.copy(); m=len(s)
            if u<0.6 and m>1:
                i,j=rng.choice(m,2,replace=False); G2[i,j]=G2[j,i]=1-G[i,j]
            elif u<0.88 and m>2:
                i,j,k=rng.choice(m,3,replace=False)
                if G[i,j]==G[i,k]: continue
                G2[i,j]=G2[j,i]=G[i,k]; G2[i,k]=G2[k,i]=G[i,j]
            else:
                i=int(rng.integers(m)); J=[j for j in range(m) if j!=i and c[j]==c[i]]; j=int(rng.choice(J+[-1])) ; s2=s.copy()
                if j<0:
                    if s[i]==1: continue
                    s2[i]-=1; s2=np.r_[s2,1]; c2=np.r_[c,c[i]]; r=G[i]*(rng.random(m)<0.7); G2=np.block([[G,r[:,None]],[r[None],np.zeros((1,1))]])
                else:
                    s2[i]-=1; s2[j]+=1
                    if s2[i]==0: ke=np.arange(m)!=i; s2=s2[ke]; c2=c[ke]; G2=G[np.ix_(ke,ke)]
            E2=energy(n,d,s2,c2,G2)
            if E2<=E or rng.random()<math.exp((E-E2)/tp):
                s,c,G,E=s2,c2,G2,E2
                if E<1e-6:
                    o=np.lexsort((c,-s)); ss=[int(x) for x in s[o]]; cs=[int(x) for x in c[o]]; g=G[np.ix_(o,o)].astype(int)
                    if psd_exact(n,ss,cs,g.tolist()):
                        key=json.dumps(canon((d,tuple(ss),tuple(int(x==1) for x in cs),tuple(sum(int(g[i,j])<<j for j in range(len(ss))) for i in range(len(ss))))),separators=(',',':')); F[key]=F.get(key,0)+1
                    break
    return F,starts
if __name__=='__main__':
    n=int(sys.argv[1]); L=set(json.dumps(x,separators=(',',':')) for x in json.load(open(sys.argv[2]))); W=int(sys.argv[3]); T=float(sys.argv[4]); tot={}; st=0
    with Pool(W) as P:
        for F,k in P.imap_unordered(run,[(n,1000*n+i,T) for i in range(W)]):
            st+=k
            for x,y in F.items(): tot[x]=tot.get(x,0)+y
    print('n',n,'starts',st,'solutions',sum(tot.values()),'different',len(tot),'of',len(L),'not in the list',len(set(tot)-L))
    by={}
    for x in tot: by[json.loads(x)[0]]=by.get(json.loads(x)[0],0)+1
    print('different solutions by d',sorted(by.items()))
