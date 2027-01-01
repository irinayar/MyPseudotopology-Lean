"""Second search for the block matrices of laws with n+10 classes, n = 2 mod 4. It compares its result with the list of tenmore.py.
usage: python tensecond.py n processes nodelimit list.json [d,d,...]
Compile tensecond.c as tenmore.c, with -o tensecond.dll. For every pair of partitions tensecond.c lists the graphs; here each
solution is checked with fractions: no triangles, the sums, and Q positive semidefinite. Pairs of partitions that reach the
limit are counted and left open; for them nothing is compared. With - in place of list.json the matrices are only
written to tensecond<n>.json, in the format of tenmore.py."""
import sys,json,time,ctypes,os
import numpy as np
from multiprocessing import Pool
from fractions import Fraction as Fr
from blocks import canon
H=os.path.dirname(os.path.abspath(__file__)); L=None
def parts(n,m):
    if n==0: yield (); return
    for a in range(1,min(n,m)+1):
        for r in parts(n-a,a): yield (a,)+r
def good(n,d,s,c,G):
    m=len(s); e=Fr(4,n-2)
    for i in range(m):
        if sum(c[i]*c[j]*s[j] for j in range(m) if G[i][j])!=s[i]+(3+d*c[i])//2: return False
        if any(G[i][j] and G[i][k] and G[j][k] for j in range(m) for k in range(j)): return False
    A=[[s[a]*s[b]*(e+c[a]*c[b]*(1-4*G[a][b])) if a!=b else s[a]*s[a]*(5+e)+s[a]*(2-2*e) for b in range(m)] for a in range(m)]
    for i in range(m):
        if A[i][i]<0 or (A[i][i]==0 and any(A[i][i:])): return False
        for r in range(i+1,m):
            if A[i][i] and A[r][i]:
                z=A[r][i]/A[i][i]; A[r]=[x-z*y for x,y in zip(A[r],A[i])]
    return True
def job(t):
    global L
    if L is None:
        L=ctypes.CDLL(H+'/tensecond.dll'); L.search2.restype=L.unconfirmed.restype=ctypes.c_longlong
        L.search2.argtypes=[ctypes.c_int,ctypes.c_longlong]+[ctypes.c_void_p]*3+[ctypes.c_void_p,ctypes.c_longlong,ctypes.c_longlong,ctypes.c_void_p]
    n,d,a,b,lim=t; z=sorted([(x,1) for x in a]+[(x,-1) for x in b],reverse=True); m=len(z)
    s=np.array([x for x,_ in z],np.int32); c=np.array([y for _,y in z],np.int32); need=(s+(3+d*c)//2).astype(np.int32)
    cap=50000; out=np.zeros((cap,m),np.uint32); nodes=ctypes.c_longlong()
    k=L.search2(m,(n-2)//4,s.ctypes.data,c.ctypes.data,need.ctypes.data,out.ctypes.data,cap,lim,ctypes.addressof(nodes)); opn=k<0; assert k<=cap
    got=set(); S=[int(x) for x in s]; C=[int(x) for x in c]
    for o in (out[:k] if not opn else out[:0]):
        G=[[int(x)>>j&1 for j in range(m)] for x in o]
        if good(n,d,S,C,G): got.add(json.dumps(canon((d,tuple(S),tuple(int(x==1) for x in C),tuple(int(x) for x in o))),separators=(',',':')))
    return (d,tuple(sorted(a)),tuple(sorted(b))),opn,got,max(k,0),nodes.value,L.unconfirmed()
if __name__=='__main__':
    n=int(sys.argv[1]); W=int(sys.argv[2]); lim=int(float(sys.argv[3])); DS=[int(x) for x in sys.argv[5].split(',')] if len(sys.argv)>5 else list(range(n//2,0,-2)); t0=time.time(); ok=True; new=sys.argv[4]=='-'; al=[]
    LI={}
    for x in (json.load(open(sys.argv[4])) if sys.argv[4]!='-' else []):
        k=(x[0],tuple(sorted(y[1] for y in x[1] if y[0]==1)),tuple(sorted(y[1] for y in x[1] if y[0]==0))); LI.setdefault(k,set()).add(json.dumps(x,separators=(',',':')))
    with Pool(W) as P:
        for d in DS:
            T=[(n,d,a,b,lim) for a in parts(n//2+d,n) for b in parts(n//2-d,n)]; op=nodes=sol=num=inl=bad=0; same=True; lo=0
            for k,o,got,c,z,u in P.imap_unordered(job,T,chunksize=4):
                nodes+=z; bad+=u; sol+=c; num+=len(got); al+=got
                if o: op+=1; lo+=len(LI.get(k,()))
                else: same&=got==LI.get(k,set()); inl+=len(LI.get(k,()))
            ok&=same
            if new: print(f'n={n} d={d}: {len(T)} pairs of partitions, {op} left open; {num} block matrices; {sol} solutions, {nodes} nodes, {bad} proposals not confirmed; {time.time()-t0:.0f} s',flush=True)
            else: print(f'n={n} d={d}: {len(T)} pairs of partitions, {op} left open; on the others {num} block matrices, in the list {inl}, {"equal" if same else "DIFFERENT"}; in the list on the open pairs {lo}; {sol} solutions, {nodes} nodes, {bad} proposals not confirmed; {time.time()-t0:.0f} s',flush=True)
    if new:
        al.sort(key=lambda x:(-json.loads(x)[0],json.loads(x)))
        with open(f'tensecond{n}.json','w') as f: f.write('[\n'+',\n'.join(al)+'\n]\n')
        print('block matrices:',len(al))
    else: print('equal on all pairs that were finished:',ok)
