# python six30_shuffle.py SEED PROCESSES : test of six30_places.py. The cycles, the orbits and the signs of every table are changed at random. The number of arrangements must not change.
import json,random,sys,time
from multiprocessing import Pool
from six30_places import solve
def job(a): return a[0],solve(a[2],a[1],{'tables':0,'no masses':0})
if __name__=='__main__':
    r=random.Random(int(sys.argv[1])); J=[]; t=time.time()
    for k in (8,9,10):
        for F,X in json.load(open(f'six30_{k}.json')):
            c=list(range(6)); r.shuffle(c); o=list(range(k)); r.shuffle(o); e=[r.choice((1,-1)) for _ in o]; G=[[f[i] for i in c] for f in F]; r.shuffle(G)
            J.append((k,G,[[e[u]*X[i][u] for u in o] for i in c]))
    r.shuffle(J); n={8:0,9:0,10:0}
    with Pool(int(sys.argv[2])) as q:
        for k,z in q.imap_unordered(job,J,chunksize=2): n[k]+=len(z)
    print('arrangements after the change',n,'%.0f s'%(time.time()-t))
