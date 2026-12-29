"compares the numbers of heavy sets of the search program with those of indep.py, for all matrices left"
import sys,json,collections
from multiprocessing import Pool
from sixtriples import matrix
import heavysets7 as h, indep
def one(a):
    i,row=a; d=h.Data(row); c=collections.Counter()
    for b,n in h.bigsets(d):
        o,st=h.sets(d,b); c['count',len(b)]+=n*st['counting conditions']; c['eig',len(b)]+=n*len(o)
    c={k:v for k,v in c.items() if v}; r=indep.run(matrix(row)[2]); return i,len(d.H),int(d.big.sum()),d.delta,c,r[:3]==(len(d.H),int(d.big.sum()),d.delta) and r[3]==c
if __name__=="__main__":
    rows=json.load(open(sys.argv[1]+'/structures_18.json')); L=[int(i) for i in sys.argv[2].split(',')]; ok=0
    with Pool(int(sys.argv[3])) as p:
        for r in p.imap_unordered(one,[(i,rows[i]) for i in L]): ok+=r[-1]; print(*r,flush=True)
    print(len(L),'matrices,',ok,'agree')
