"""Two tests of reader29.py.  1. A true law with 30 patterns (all numbers of the reader multiplied by 3, 30 instead of 29 patterns, without the limits for the
counts that only hold for 29): for random known parts the other patterns of the law must be among the possible ones and satisfy every row.
2. Damaged certificates must be rejected."""
import numpy as np,pickle,itertools,zlib,sys,copy
from collections import Counter
s=open('reader29.py').read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(a,s.count(a)); s=s.replace(a,b)
r("(340 if a==b else -20)","(1020 if a==b else -60)"); r("room=[160-","room=[480-"); r("L=340-","L=1020-"); r("m=Fr(16)","m=Fr(48)"); r("Fr(180,5+u)","Fr(540,5+u)"); r("left=29-k","left=30-k"); r("max(13-h,","max(-99,"); r("16-h)","99)"); r("max(6-h,","max(-99,"); r("11-h)","99)"); r("-5-h,5-h","-99,99")
r("    if not set(z.tolist())<=set(zb): return 'FALSE: candidates',0\n","    zb=z.tolist(); yb=zlib.compress(np.rint(24*(lambda q:q/np.abs(q).max(1)[:,None])(np.array([vec(b) for b in zb])@np.linalg.pinv(np.array(R,float),rcond=1e-9,hermitian=True))).astype(np.int8).tobytes())\n")
r("    ends=0\n","    return zb,ub,row,left\n    ends=0\n")
G={'__name__':'x'}; exec(s,G)
# the law: pairs (i,i'), field with 9 elements a+bi over F_3
F=[(a,b) for a in range(3) for b in range(3)]; mul=lambda x,y:((x[0]*y[0]-x[1]*y[1])%3,(x[0]*y[1]+x[1]*y[0])%3); sq={mul(x,x) for x in F if x!=(0,0)}
chi=lambda x:0 if x==(0,0) else 1 if x in sq else -1; C=np.array([[chi(((a[0]-b[0])%3,(a[1]-b[1])%3)) for b in F] for a in F])
H=np.array([[1]*12]+[[-1]+[1 if ((j-i)%11 in (1,3,4,5,9) or i==j) else -1 for j in range(11)] for i in range(11)])
if not (H@H.T==12*np.eye(12)).all(): H=np.array([[1]*12]+[[1]+[1 if (j-i)%11 in (1,3,4,5,9) else -1 for j in range(11)] for i in range(11)])
assert (H@H.T==12*np.eye(12)).all(); H=H*H[:,[0]]           # first column constant
X=[]; w=[]
for k in range(12): u=H[k,1:10]; X.append(np.r_[u,-u]); w.append(40)
for j in range(9):
    for e in (1,-1): a=C[j].copy(); b=a.copy(); a[j]=e; b[j]=-e; X.append(np.r_[a,b]); w.append(30)
X=np.array(X); w=np.array(w); assert ((X.T*w)@X==1080*np.eye(18)-60).all() and (w@X==0).all() and len({tuple(x) for x in X}|{tuple(-x) for x in X})==60; print('law with',len(X),'patterns, weights',Counter(w.tolist()))
bits=lambda M:[int(x) for x in (np.asarray(M)==1).astype(np.int64)@(1<<np.arange(18))]
NT=40; rng=np.random.default_rng(4); n=bad=0; tight=0; B=np.array(bits(X))
for t in range(NT):
    k=int(rng.integers(13,21)); I=rng.permutation(30)[:k]; O=np.setdiff1d(np.arange(30),I); z,ub,row,left=G['check']((B[I].tolist(),w[I].tolist(),[],b'',None)); 
    pos={b:i for i,b in enumerate(z)}; assert all(int(b) in pos for b in B[O]),'a pattern of the law is missing'
    v=np.zeros(len(z),np.int64); g=np.zeros(len(z),np.int64)
    for o in O: v[pos[int(B[o])]]=w[o]; g[pos[int(B[o])]]=1
    if t%10==0: print(t,k,len(z),flush=True)
    N=[('e',a,b) for a in range(18) for b in range(a)]+[('t',)]+[('m',a) for a in range(18)]+[('v',pos[int(B[o])]) for o in O]+[('n',)]+[('s',a,s) for a in range(18) for s in (1,-1)]+[('p',a,b,s,t) for a in range(18) for b in range(a) for s in (1,-1) for t in (1,-1)]
    for name in N:
        e,f,lo,hi=row(name); y=int(e@v)+int(f@g); n+=1; bad+=(lo is not None and y<lo) or (hi is not None and y>hi); tight+=y in (lo,hi)
print(NT,'random known parts of 13 to 20 patterns: rows',n,'violated',bad,'with equality',tight)
cert=pickle.load(open('cert2.pkl','rb'))[0]; J=list(cert); res=Counter(); LOG=[]; CA=[]
s=open('reader29.py').read(); r("        return top<low\n","        LOG.append((top,low)); return top<low\n"); r("    if not set(z.tolist())<=set(zb)","    CA.append(set(z.tolist()))\n    if not set(z.tolist())<=set(zb)"); H={'__name__':'x','LOG':LOG,'CA':CA}; exec(s,H)
def slack(): t,l=LOG[-1]; return round(float((l-t)/max(1,abs(l))),3)
for t in range(400):
    c=cert[J[int(rng.integers(len(J)))]]; K,wt,zb,yb,tr=copy.deepcopy(c); m=[(a,int(b)) for a,b in tr[1]]; i=int(np.argmax([abs(b) for a,b in m])) if t%2 else int(rng.integers(len(m))); kind=t%5; gone=None
    if kind==0: m[i]=(m[i][0],-m[i][1]); nm='sign of one multiplier changed'
    elif kind==1: m[i]=(m[i][0],2*m[i][1]); nm='one multiplier doubled'
    elif kind==2: gone=zb[-1]; zb=zb[:-1]; yb=zlib.compress(zlib.decompress(yb)[:-18]); nm='one possible pattern left out'
    elif kind==3: del m[i]; nm='one row left out'
    else: wt=list(wt); wt[0]=25-wt[0]; nm='one weight changed'
    LOG.clear(); q=H['job']((0,(K,wt,zb,yb,('L',m))))[2]; res[nm,q]+=1
    if q=='proof':              # accepted: the changed combination is still a contradiction.  Relative gap before and after the change
        a=slack(); g=gone in CA[-1]; H['job']((0,c)); print('accepted:',nm,'| gap before',slack(),'after',a,'| the pattern left out was possible' if g else '')
for k,v in sorted(res.items()): print(k,v)
