"""python check126.py certificates126.npz
Checks the 4609 certificates again from the arrays alone. It imports no other program. Patterns are 18-bit numbers, bit i set for x_i=-1. Integers only.
Unit: w=20v, so the probability is w/3400."""
import numpy as np,sys,itertools
from collections import Counter
z=np.load(sys.argv[1]); pat=lambda b:np.array([1-2*(int(b)>>i&1) for i in range(18)],np.int64)
Z=np.array([[1]*6+[1 if b//3==t else -1 for b in range(12)] for t in range(4)],np.int64)       # the four classes constant on the first six sites, w=100
ALL=np.array([[-1 if i in s else 1 for i in range(18)] for s in itertools.combinations(range(1,18),9)],np.int64); six=ALL[:,:6].sum(1); ALL=ALL[six==0]  # balanced on the first six sites
assert len(ALL)==9240
W=lambda g:(g*g-4)//32
part=[tuple(x[:6]) for x in ALL]; H0=20*(180*np.eye(18,dtype=np.int64)-10)-100*Z.T@Z; WZ=100*W(ALL@Z.T).sum(1)
def check(n):
    R=[pat(b) for b in z['ten'][n]]; R=[r if r[0]>0 else -r for r in R]; ids=[int(np.flatnonzero((ALL==r).all(1))[0]) for r in R]; assert len(set(ids))==10
    sp=[part[i] for i in ids]; assert all(sp[2*k]==sp[2*k+1] for k in range(5)) and len(set(sp))==5
    # w=150 for the first eight rows, w>=140 for the last two. Condition for a row x: 10 w(x)+sum W(x,y)w(y)<=1600, so 10 w(x)<=cap(x)
    cap=1600-WZ
    for i,w in zip(ids,[150]*8+[140]*2): t=W(ALL@ALL[i]); t[i]=0; cap=cap-w*t
    if not z['linear'][n]: return any(cap[i]<10*w for i,w in zip(ids,[150]*8+[140]*2))
    # Q symmetric, mu>=0: the sum of w(x) x^TQx over all unknown rows is a fixed number, but its least value is larger
    Q=z['Q'][n]; m5,m=map(int,z['mu'][n]); assert (Q==Q.T).all() and abs(Q).max()<2**40 and min(m5,m)>=0
    H=H0-150*sum(np.outer(r,r) for r in R[:8]); q=((ALL@Q)*ALL).sum(1)
    low=-sum(int(a)*int(b) for a,b in zip(Q.ravel(),H.ravel()))*10-10*m*(17-2)          # at most 17 further rows, two of them in the fifth split
    for i in ids[8:]:
        if cap[i]<1400: return True
        low+=min(int(q[i])*1400,int(q[i])*int(cap[i]))
    for c in np.flatnonzero((q<0)&(cap>0)):
        if part[c] in sp: continue                                                       # these splits have no further rows
        low+=min(0,int(q[c])*int(cap[c])+10*m)
    return low>0
if __name__=='__main__':
    from multiprocessing import Pool
    with Pool(int(sys.argv[2]) if len(sys.argv)>2 else 4) as p: r=p.map(check,range(len(z['Q'])),chunksize=20)
    print('certificates',len(r),'accepted',sum(r),'not accepted',[i for i,x in enumerate(r) if not x][:20])
