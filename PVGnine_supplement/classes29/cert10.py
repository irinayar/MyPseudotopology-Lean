"""Types of ten classes: one certificate for each type that the linear program of lpfive.py excludes, with 7<=v<=8 for the fifth pair.  The other types are treated in finish.py."""
import pickle,sys,time
from tree import *
from collections import Counter
def one(a):
    q,l=a; two={k:(924*k+int(P[q[k]][0]),924*k+int(P[q[k]][1]),150) for k in range(4)}; p=4+l[0]; ch={3696+l[1]:140,3696+l[2]:140}; K=kernel(two); k,d=leaf(two,ch,{p:2},17,K)
    if k=='closed': return k,value(two,ch,{p:2},17,d[0],d[1])>0,d[0],d[1]
    return k,None,None,None
if __name__=='__main__':
    t0=time.time(); O=pickle.load(open('five_orb.pkl','rb')); A=[(v[0][0],v[0][1]) for v in O if v[0][2]!=0]; B=[(v[0][0],v[0][1]) for v in O if v[0][2]==0]
    with ProcessPoolExecutor(int(sys.argv[1])) as ex:
        r=[]
        for x in ex.map(one,A,chunksize=10):
            r.append(x)
            if len(r)%200==0: print(len(r),Counter((y[0],y[1]) for y in r),'%.0f s'%(time.time()-t0),flush=True)
    print('types',len(A),Counter((x[0],x[1]) for x in r),'others',len(B),'%.0f s'%(time.time()-t0)); pickle.dump((A,r,B),open('cert10.pkl','wb'))
