# independent: partitions of a and b, then all bipartite block graphs with the right closed degrees, then least eigenvalue of the full matrix
import sys,numpy as np,itertools,time
def parts(n,m):
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for p in parts(n-k,k): yield (k,)+p
def psd(s,t,rows,n):
    e=4/(n-2);p=len(s);m=p+len(t);sz=np.sqrt(np.array(s+t,float));col=np.array([1]*p+[-1]*len(t));H=np.zeros((m,m))
    for i,c in enumerate(rows):
        for j in c: H[i,p+j]=H[p+j,i]=1
    return np.linalg.eigvalsh((2-2*e)*np.eye(m)+np.outer(sz,sz)*(np.outer(col,col)-1+e+4*np.eye(m)+4*H))[0]>-1e-9
def run(n):
    e=4/(n-2);tot=0;good=[];t0=time.time()
    for E in range(1,(n-6)//2):
        D=(n-6)//2-E
        if D<E: continue
        a,b=2*E+3,2*D+3
        PB=list(parts(b,E))
        for s in parts(a,D):
            if len(s)>12: pass
            for t in PB:
                q=len(t)
                if q>14:   # many blocks: test one block of A with every possible type of neighbourhood
                    from collections import Counter
                    cnt=sorted(Counter(t).items()); dead=False
                    for x in set(s):
                        fine=False
                        for ch in itertools.product(*[range(m+1) for _,m in cnt]):
                            if sum(k*z for k,(z,_) in zip(ch,cnt))!=D-x: continue
                            cols=[];o=0;tt=[]
                            for k,(z,m) in zip(ch,cnt): cols+=range(o,o+k);o+=m;tt+=[z]*m
                            if psd((x,),tuple(tt),[tuple(cols)],n): fine=True;break
                        if not fine: dead=True;break
                    if dead: continue
                subs={}
                for x in set(s):
                    subs[x]=[c for r in range(q+1) for c in itertools.combinations(range(q),r) if sum(t[j] for j in c)==D-x] if q<=14 else None
                if any(v is None for v in subs.values()): skipped.append((n,D,E,s,t)); continue
                if any(not v for v in subs.values()): continue
                if not psd((),t,[],n): continue
                need=[E-x for x in t]
                def rec(i,need,rows,last):
                    if i==len(s):
                        if any(need): return
                        yield list(rows); return
                    for idx,c in enumerate(subs[s[i]]):
                        if i and s[i]==s[i-1] and idx<last: continue
                        if any(need[j]<s[i] for j in c): continue
                        nn=need[:]
                        for j in c: nn[j]-=s[i]
                        if not psd(s[:i+1],t,rows+[c],n): continue
                        yield from rec(i+1,nn,rows+[c],idx)
                for rows in rec(0,need,[],0):
                    tot+=1; sz=np.sqrt(np.array(s+t,float)); m=len(sz); p=len(s); col=np.array([1]*p+[-1]*q); H=np.zeros((m,m))
                    for i,c in enumerate(rows):
                        for j in c: H[i,p+j]=H[p+j,i]=1
                    M=(2-2*e)*np.eye(m)+np.outer(sz,sz)*(np.outer(col,col)-1+e+4*np.eye(m)+4*H)
                    if np.linalg.eigvalsh(M)[0]>-1e-9: good.append((D,E,s,t))
    print("second n",n,"block graphs",tot,"psd",len(good),len(set(good)),"skipped",len(skipped),round(time.time()-t0,1),"s",good[:3],flush=True)
skipped=[]
run(int(sys.argv[1]))
