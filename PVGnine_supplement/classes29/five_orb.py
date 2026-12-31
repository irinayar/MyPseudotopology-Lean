"""the 9698 sets of ten classes up to symmetry"""
import pickle,sys,time
from orb10 import *
def cn(L): return [canon(np.r_[X8(q),C[[l[1],l[2]]]]) for q,l in L]
if __name__=='__main__':
    t0=time.time(); r=pickle.load(open('lpfive.pkl','rb')); T=[(t[0],t[1],x[0]) for t,x in r]; ch=[[(a,b) for a,b,_ in T[i:i+100]] for i in range(0,len(T),100)]
    with ProcessPoolExecutor(4) as ex: k=sum(ex.map(cn,ch),[])
    D=defaultdict(list)
    for n,x in enumerate(k): D[x].append(n)
    print('orbits',len(D),'open orbits',sum(any(T[n][2]==0 for n in v) for v in D.values()),'mixed',sum(len({T[n][2] for n in v})>1 for v in D.values()),'%.0f s'%(time.time()-t0)); pickle.dump([[T[n] for n in v] for v in D.values()],open('five_orb.pkl','wb'))
