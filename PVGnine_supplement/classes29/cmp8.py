"""compares the types of again8.py with those of orb8.py, and looks for the 356 sets of the search for 29 patterns among them"""
import orb8,numpy as np,json
Z=np.load('eight.npz'); g=np.load('again8.npy'); H=[];L=[]
# orb8.canon takes indices of pairs; give it the classes through a small table
def keys(c):
    orb8.bits=c.reshape(-1).astype(np.int64); orb8.P=np.arange(len(c)*8).reshape(-1,2); s=np.arange(len(c)*4).reshape(-1,4); return orb8.canon(s)
for i in range(0,len(g),40000): h,l=keys(g[i:i+40000]); H.append(h); L.append(l)
u=np.unique(np.stack([np.concatenate(H),np.concatenate(L)],1),axis=0); K=np.load('orb8.npz')['key']; print('types',len(u),'first enumeration',len(K),'equal',u.shape==K.shape and bool((u==K).all()))
# control: the 356 known sets
J=json.load(open('../sets12.json')); W=np.load('../twelve_roots.npy'); X=[]
for r,cols,v2 in J:
    T_=np.array([[int(t)>>q&1 for t in W[r]] for q in range(4)]+[[c>>x&1 for x in range(12)] for c in cols]); v=np.array(v2)
    z=(T_[:4]==0).all(0); B=T_[4:].T; tr=[np.flatnonzero(B[i]==0) for i in np.flatnonzero(z)]; o=np.concatenate(tr); assert sorted(o)==list(range(12)); e=[i for i in range(12) if not z[i]]; e.sort(key=lambda i:tuple(T_[:4,i])); X.append([sum(int(B[i][o[t]])<<t for t in range(12)) for i in e])
h,l=keys(np.array(X)); k={tuple(a) for a in K.tolist()}; print('known sets found',sum(t in k for t in zip(h.tolist(),l.tolist())),'of',len(X),'types',len(set(zip(h.tolist(),l.tolist()))))
