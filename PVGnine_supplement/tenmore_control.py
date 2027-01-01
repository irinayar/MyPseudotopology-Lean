"""Controls for tenmore_check.py: wrong certificates must be rejected.  usage: python tenmore_control.py"""
import json,random
from tenmore_check import check
A=json.load(open('tenmore22.json')); X=json.load(open('tenmore_cert22.json')); rng=random.Random(1); n=22
cnt={}
def run(name,st,ct):
    try: ok=check(n,st,ct)[0]
    except (AssertionError,ValueError): ok=False
    a=cnt.setdefault(name,[0,0]); a[0]+=1; a[1]+=ok
size=lambda s: len(s[1])
for i,(s,c) in enumerate(zip(A,X)):
    if size(s)>14: continue
    run('the certificate itself',s,c)
    run('u0 smaller by 1 percent of |u0|+|u1| and by 100',s,dict(c,u0=c['u0']-(abs(c['u0'])+abs(c['u1']))//100-100))
    run('u1 smaller by 1 percent of |u1|',s,dict(c,u1=c['u1']-abs(c['u1'])//100-1))
    run('Y and Y1 exchanged',s,dict(c,Y=c['Y1'],Y1=c['Y']))
    js=[j for j,t in enumerate(A) if j!=i and len(X[j]['Y'])==len(c['Y'])]
    if js: run('the certificate of another block matrix of the same size',s,X[rng.choice(js)])
    G=[r[:] for r in s[2]]; a,b=rng.sample(range(size(s)),2); G[a][b]^=1; G[b][a]^=1
    run('one join of the block matrix changed',[s[0],s[1],G],c)
for k,(a,b) in cnt.items(): print(f'{k}: {b} of {a} accepted')
