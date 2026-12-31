"""Check of the structure that follows from the matrix with the rows 0,0,0,0,7,7,11,11,13,13,14,14 (hand argument):
A={i,j,k1..k4}, B the other twelve sites.  Four classes z_t are constant on A, B falls into triples B_t, z_t=+ on A and B_t, - elsewhere, v=5.
All other classes are balanced on A and on B.  Tested on the 356 sets and, for the equations, with exact integers."""
import json,numpy as np
from collections import Counter
J=json.load(open('../sets12.json')); W=np.load('../twelve_roots.npy'); C=Counter()
for r,cols,v2 in J:
    T=np.array([[int(t)>>q&1 for t in W[r]] for q in range(4)]+[[c>>x&1 for x in range(12)] for c in cols]); X=1-2*np.vstack([np.zeros((2,12),int),T]).T; v2=np.array(v2)
    z=(X[:,:6]==1).all(1); assert z.sum()==4 and (v2[z]==10).all() and (v2[~z]==15).all(); assert ((X[z][:,6:]==1).sum(0)==1).all() and ((X[z][:,6:]==1).sum(1)==3).all()
    Y=X[~z]; assert (Y[:,:6].sum(1)==0).all() and (Y[:,6:].sum(1)==0).all() and (Y[:,6:].sum(0)==0).all()
    tr=X[z][:,6:]==1; F=np.array([Y[:,6:][:,t].sum(1) for t in tr]).T; C[tuple(sorted(tuple(sorted(np.abs(f))) for f in F))]+=1
    s=[tuple(y) for y in Y[:,:6]]; D=Counter(s); assert sorted(D.values())==[2]*4
print('all',len(J),'sets have the structure'); print(len(C),C.most_common(5))
# the matrix that is left for the other 25 classes
A=range(6); z=[np.r_[np.ones(6,int),[1 if b//3==t else -1 for b in range(12)]] for t in range(4)]; R=180*np.eye(18,dtype=int)-10-5*sum(np.outer(a,a) for a in z)
print(np.unique(R[:6,6:]),R[0,:6],R[6,6:]); 
