# python four30_ten.py PROCESSES : second method for ten moving orbits (no fixed class), only integers
# Every orbit gives a vector t (six fixed sites, four cycle sums / sqrt 3); G = 3 t.t' is an integer. The matrix of sqrt(M M') t.t' is 180 (I - h h^T), all h >= 0
# after a change of signs. So G_ij = -540 g_i g_j (i != j) with g = h/sqrt M, and 540/M_i = G_ii + 540 g_i^2.
import sys,time,itertools as I,numpy as np
from multiprocessing import Pool
V=[x+s for s in I.product((-3,-1,1,3),repeat=4) for x in I.product((-1,1),repeat=6) if sum(x)+sum(s)==0 and any(abs(z)==1 for z in s)]
A=np.array(V); D=np.array([3]*6+[1]*4); G=(A*D)@A.T; n=len(V); IX={v:i for i,v in enumerate(V)}
def canon2(i,j): # smallest image of the ordered pair under permutations of the sites and of the cycles and a common sign
    b=None
    for e in (1,-1):
        c=(tuple(sorted((e*V[i][a],e*V[j][a]) for a in range(6))),tuple(sorted((e*V[i][a],e*V[j][a]) for a in range(6,10))))
        if b is None or c<b: b=c
    return b
def clique(C,ok,size):
    if size==0: yield []; return
    if len(C)<size: return
    for z,c in enumerate(C):
        for r in clique([d for d in C[z+1:] if ok[c,d]],ok,size-1): yield [c]+r
def job(p):
    i,j=p; Gi,Gj=G[i],G[j]; a=-G[i,j]; out=[]; trip=0; big=0
    for l in np.nonzero((Gi<0)&(Gj<0))[0]:
        trip+=1; b,c=-G[i,l],-G[j,l]; Gl=G[l]                 # a=540 gi gj, b=540 gi gl, c=540 gj gl
        m=(Gi<=0)&(Gj<=0)&(Gl<=0)&(Gi*c==Gj*b)&(Gi*c==Gl*a)    # proportional to (gi,gj,gl), or all zero
        m[[i,j,l]]=False; C=np.nonzero(m)[0]
        if len(C)<7: continue
        big+=1
        # for two such vectors q,r: G_qr = - 540 gq gr = - Gqi Grj / a
        ok=(G[np.ix_(C,C)]*a==-np.outer(Gi[C],Gj[C])); np.fill_diagonal(ok,False)
        ok=ok&ok.T
        # two vectors t,-t are the same type up to the sign; they can only occur together if no other h is positive
        for r in clique(list(range(len(C))),ok,7): out.append(tuple(sorted([int(i),int(j),int(l)]+[int(C[x]) for x in r])))
    return trip,big,out
if __name__=='__main__':
    z=time.time(); seen={}
    first=[i for i in range(n) if V[i][:6]==tuple(sorted(V[i][:6])) and V[i][6:]==tuple(sorted(V[i][6:]))]
    for i in first:
        for j in range(n):
            if G[i,j]<0 and A[i].tolist()!=(-A[j]).tolist(): seen.setdefault(canon2(i,j),(i,j))
    L=list(seen.values()); print('vectors',n,'pairs',len(L),f'{time.time()-z:.0f} s',flush=True)
    with Pool(int(sys.argv[1])) as q: R=q.map(job,L,chunksize=8)
    S={s for r in R for s in r[2]}; print('triples',sum(r[0] for r in R),'with at least 7 further vectors',sum(r[1] for r in R),'sets of ten',len(S))
    # exactly two positive h: then t_i = -t_j, and the other eight vectors are orthogonal to each other and to t_i
    O=(G==0); best=0; cnt=0
    def grow(C,d):
        global best,cnt
        best=max(best,d)
        if d==9: cnt+=1; return
        C=list(C)
        while len(C)>=9-d: c=C.pop(0); grow([x for x in C if O[c,x]],d+1)
    for i in first: grow([x for x in range(n) if O[i,x] and V[x]>tuple(-y for y in V[x])],1)
    print('largest number of orthogonal vectors',best,'sets of nine',cnt,f'{time.time()-z:.0f} s')
