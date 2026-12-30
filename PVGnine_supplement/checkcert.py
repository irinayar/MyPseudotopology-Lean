"""Checks the certificates for Proposition 1.22 (ii) without linear programs.  Only integers are used.  Unit of probability: 1/170.
A type is a set of r balanced patterns with pairwise products -2 (file types<r>.pkl, from fewtypes.py).  Suppose that they have the
probability 8 units in a law with exactly 29 patterns.  Let z run over the balanced classes with products +-2 with all r patterns.
Then sum_z v_z = 170-8r, sum_z v_z z_i z_j = -10-8 G_ij for i<j (G = X^T X), 0 <= v_z <= 8, and at most N = 29-r of the v_z are not 0.
In short: A v = b.  Bounds are integers U_z with v_z <= U_z/Q, Q=10^6, at the start U_z = 8Q.
Round k has for some z integers y (unit 1/q) and mu >= 0.  As v >= 0 and sum_w v_w Q/U_w <= N,
   q v_z = y.b + sum_w (q[w=z] - y.A_w) v_w <= y.b + mu N + sum_w max(0, Q(q[w=z] - y.A_w) - floor(mu Q^2/U_w)) U_w/Q^2 .
The last line: integers y and l >= 0 with  Q y.b > N l + sum_w max(0, (y.A_w) U_w - l).  This is a contradiction, because
   Q y.b = sum_w (y.A_w) U_w (v_w Q/U_w) <= l sum_w v_w Q/U_w + sum_w max(0, (y.A_w) U_w - l)  (for v_w Q/U_w between 0 and 1).
usage: checkcert.py r [processes]     needs types<r>.pkl and the folder cert<r>"""
import itertools,sys,os,pickle,time
import numpy as np
from multiprocessing import Pool
Q=10**6
B=np.array([[1 if (i==0 or i in s) else -1 for i in range(18)] for s in map(set,itertools.combinations(range(1,18),8))],dtype=np.int64)
I,J=np.triu_indices(18,1)
def check(a):
    r,t=a; f=f'cert{r}/{t}.npz'
    if not os.path.exists(f): return t,'no certificate',0
    X=np.array([c for c,n in pickle.load(open(f'types{r}.pkl','rb'))[t] for _ in range(n)],np.int64).T
    assert X.shape==(r,18) and (abs(X)==1).all() and not X.sum(1).any() and (X@X.T==20*np.eye(r,dtype=int)-2).all()
    Z=B[(abs(B@X.T)==2).all(1)]; m=len(Z); G=X.T@X; N=29-r; b=[int(x) for x in -10-8*G[I,J]]+[170-8*r]
    A=np.r_[(Z[:,I]*Z[:,J]).T,np.ones((1,m),np.int64)]; c=np.load(f); U=[8*Q]*m
    for k in range(int(c['rounds'][0])):
        q=int(c[f'q{k}'][0]); V=U[:]; Y=c[f"Y{k}"].astype(np.int64); assert (abs(Y)<2**50).all()
        for z,y,mu in zip(c[f'z{k}'].tolist(),Y,c[f'mu{k}'].tolist()):
            assert mu>=0; e=(-(y@A)).tolist(); e[z]+=q; s=(sum(p*x for p,x in zip(y.tolist(),b))+mu*N)*Q*Q
            for w in range(m):
                d=e[w]*Q-mu*Q*Q//U[w]
                if d>0: s+=d*U[w]
            V[z]=min(V[z],max(1,-(-s//(q*Q))))
        U=V
    y=c['y'].astype(np.int64); l=int(c['l'][0]); assert l>=0 and abs(y).max()<2**50
    g=Q*sum(p*x for p,x in zip(y.tolist(),b))-N*l-sum(max(0,p*u-l) for p,u in zip((y@A).tolist(),U))
    return t,'excluded' if g>0 else 'NOT excluded',g/(N*l+1)
if __name__=='__main__':
    r=int(sys.argv[1]); n=len(pickle.load(open(f'types{r}.pkl','rb'))); t0=time.time(); L={}; M=[]
    with Pool(int(sys.argv[2]) if len(sys.argv)>2 else 8) as p:
        for t,s,m in p.imap(check,[(r,t) for t in range(n)]):
            L.setdefault(s,[]).append(t)
            if s!='no certificate': M.append((m,t))
    print(r,'patterns:',n,'types.',*(f'{s}: {len(x)}'+('' if s=='excluded' else ' '+str(x))+'.' for s,x in L.items()),'Smallest relative margins (type):',*(f'{m:.2e} ({t})' for m,t in sorted(M)[:3]),round(time.time()-t0),'s')
