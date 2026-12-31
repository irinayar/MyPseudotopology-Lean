# exact check of the weights in every surviving set, then classes under: order of the sites, order of the patterns in a group, exchange of the groups
import numpy as np,itertools,pickle,json
from collections import Counter
A=np.load('twelve_roots.npy')
def pat(ty,cols):          # the twelve patterns as rows, sites i,j,k_1..k_4 and the twelve other sites
    s=1-2*(ty>>4); return np.array([s,s]+[s*(1-2*(ty>>r&1)) for r in range(4)]+[s*(1-2*np.array([T>>x&1 for x in range(12)])) for T in cols]).T.astype(np.int64)
def rk(M,p=1000003):
    M=[[int(x)%p for x in r] for r in M]; r=0
    for c in range(len(M[0])):
        k=next((i for i in range(r,len(M)) if M[i][c]),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r]; inv=pow(M[r][c],-1,p); M[r]=[x*inv%p for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]: f=M[i][c]; M[i]=[(x-f*y)%p for x,y in zip(M[i],M[r])]
        r+=1
    return r
def sets(ty,cols): # 16 sets T as 12-bit numbers
    return [sum((int(ty[x])>>r&1)<<x for x in range(12)) for r in range(4)]+[int(c) for c in cols]
def weights(T):
    rows=[[int(x<6) for x in range(12)],[int(x>=6) for x in range(12)]]+[[t>>x&1 for x in range(12)] for t in T]
    rhs=[16,16]+[6 if bin(t).count('1')==6 else 22 for t in T]     # sums of 2d
    assert sorted(bin(t).count('1') for t in T)==[6]*4+[7]*12 and all(sum(t>>x&1 for t in T)==9 for x in range(12))
    d=np.linalg.lstsq(np.array(rows,float),np.array(rhs,float),rcond=None)[0]; d2=[int(x) for x in np.rint(d)]
    ok=all(sum(a*b for a,b in zip(r,d2))==h for r,h in zip(rows,rhs)); return rk(rows),ok,tuple(16-x for x in d2)
TAB=None
def canon(T,v2):
    global TAB
    L=[x for x in range(12) if v2[x]==10]; H=[x for x in range(12) if v2[x]==15]
    o=[x for x in L if x<6]+[x for x in H if x<6]+[x for x in L if x>=6]+[x for x in H if x>=6]
    if TAB is None:
        P=[]
        for e in (0,1):
            for a in itertools.permutations(range(2)):
                for b in itertools.permutations(range(2,6)):
                    for c in itertools.permutations(range(6,8)):
                        for d in itertools.permutations(range(8,12)):
                            p=a+b+c+d; P.append([(x+6*e)%12 for x in p])
        P=np.array(P); r=np.arange(4096); TAB=sum(((r[None]>>x)&1)<<P[:,x][:,None] for x in range(12)).astype(np.int16)
    t=np.array([sum((q>>o[k]&1)<<k for k in range(12)) for q in T]); C=np.sort(TAB[:,t],axis=1)
    return tuple(C[np.lexsort(C.T[::-1])[0]].tolist())
if __name__=='__main__':
    R,sol=pickle.load(open('twelve_all.pkl','rb')); prof=Counter(); cl={}
    for i,s in sol.items():
        u=sorted({tuple(sorted(c)) for c in s}); print(i,'written',len(s),'different',len(u),flush=True); n=Counter()
        for c in u:
            T=sets(A[i],c) if np.ndim(A[i]) else None
            r,ok,v2=weights(T); prof[(r,ok,tuple(sorted(v2)))]+=1
            if r==12 and ok and sorted(v2)==[10]*4+[15]*8 and sum(v2[:6])==80: k=canon(T,v2); n[k]+=1; cl.setdefault(k,(i,c))
        print(i,'classes',len(n),flush=True)
    print('rank, equations hold, doubled weights:',dict(prof)); print('classes in all',len(cl)); json.dump([[i,list(map(int,c)),weights(sets(A[i],c))[2]] for i,c in cl.values()],open('sets12.json','w'))
