"""Laws with n+10 classes, n = 2 mod 4: all possible block matrices S (Proposition on n+10 classes).
usage: python tenmore.py n processes [d,d,...]      writes tenmore<n>.json

Compile tenmore.c first, for example with the clang of a Lean toolchain:
  clang -O3 -march=native -fno-builtin -fno-math-errno -mno-stack-arg-probe -shared -nostdlib tenmore.c -o tenmore.dll
The parts A and B have n/2+d and n/2-d sites. For every partition of A and of B into blocks, tenmore.c lists all graphs on
the blocks without triangles such that, for a block of size k, the sizes of the joined blocks in its own part minus the sizes
of the joined blocks in the other part give k+(3+d)/2 in A and k+(3-d)/2 in B, and such that Q is positive semidefinite.
A result is written as [d, [[part, size], ...], adjacency matrix], where part is 1 for A, up to permutations of the blocks."""
import sys,json,time,ctypes,os
import numpy as np
from multiprocessing import Pool
from blocks import canon
H=os.path.dirname(os.path.abspath(__file__)); L=None
def partitions(n,m):
    if n==0: yield (); return
    for a in range(min(n,m),0,-1):
        for r in partitions(n-a,a): yield (a,)+r
def job(t):
    global L
    if L is None:
        L=ctypes.CDLL(H+'/tenmore.dll'); L.search.restype=L.unconfirmed.restype=ctypes.c_longlong
        L.search.argtypes=[ctypes.c_int]+[ctypes.c_void_p]*3+[ctypes.c_int,ctypes.c_void_p,ctypes.c_longlong,ctypes.c_longlong,ctypes.c_void_p]
    n,d,b,a=t; z=sorted([(-x,0) for x in b]+[(-x,1) for x in a]); m=len(z)
    s=np.array([-x for x,_ in z],np.int32); side=np.array([y for _,y in z],np.int32); need=s+np.where(side==1,(3+d)//2,(3-d)//2).astype(np.int32)
    cap=20000; out=np.zeros((cap,m),np.uint32); nodes=ctypes.c_longlong()
    c=L.search(m,s.ctypes.data,side.ctypes.data,need.ctypes.data,(n-2)//4,out.ctypes.data,cap,10**13,ctypes.addressof(nodes)); assert 0<=c<=cap
    return set(canon((d,tuple(map(int,s)),tuple(map(int,side)),tuple(map(int,o)))) for o in out[:c]),c,nodes.value,L.unconfirmed()
if __name__=='__main__':
    n=int(sys.argv[1]); W=int(sys.argv[2]); DS=[int(x) for x in sys.argv[3].split(',')] if len(sys.argv)>3 else range(n//2,0,-2); t0=time.time(); al=[]
    with Pool(W) as P:
        for d in DS:
            T=[(n,d,b,a) for b in (partitions(n//2-d,n) if n//2>d else [()]) for a in partitions(n//2+d,n)]; got=set(); z=np.zeros(3,np.int64)
            for r,c,k,u in P.imap_unordered(job,T,chunksize=4): got|=r; z+=(c,k,u)
            print(f'n={n} d={d}: {len(T)} pairs of partitions, {len(got)} block matrices; {z[0]} solutions, {z[1]} nodes, {z[2]} proposals not confirmed; {time.time()-t0:.0f} s',flush=True); al+=sorted(got)
    with open(f'tenmore{n}.json' if len(sys.argv)<4 else f'tenmore{n}_{sys.argv[3]}.json','w') as f: f.write('[\n'+',\n'.join(json.dumps(x,separators=(',',':')) for x in al)+'\n]\n')
    print('block matrices:',len(al))
