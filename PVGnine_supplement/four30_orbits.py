# the 64 possible fixed classes for a symmetry of order 3 with four cycles, and their sets of F elements up to permutations of the six fixed sites and of the four cycles
# python four30_orbits.py F : prints the number of orbits, the number of sets, and for every orbit the exchanges that are used for sorting and the number of sets
import itertools as I
def patterns():
    L=[]
    for t in range(4):
        for c in I.product((1,-1),repeat=4):
            for o in I.product((1,-1),repeat=3):
                if (1 if t else 3)+3*sum(c)+sum(o)==0: L.append((t,)+c+o)
    return L
def full(p): # (sites 0..5, cycles)
    t=p[0]; return tuple(-1 if t==a else 1 for a in (1,2,3))+p[5:]+p[1:5]
def back(x):
    if sum(x[:3])<0: x=tuple(-z for z in x)
    t=0 if sum(x[:3])==3 else 1+x[:3].index(-1); return (t,)+x[6:]+x[3:6]
def act(x,a): return tuple(x[i] for i in a)
def norm(x): return max(x,tuple(-z for z in x))
A=[s+c for s in I.permutations(range(6)) for c in I.permutations(range(6,10))]
def sym(X,a): return {norm(act(x,a)) for x in X}==X
def swap(i,j): a=list(range(10)); a[i],a[j]=a[j],a[i]; return tuple(a)
def orbits(f):
    L=[norm(full(p)) for p in patterns()]; seen=set(); R=[]
    import functools
    idx={x:i for i,x in enumerate(L)}; perm=[[idx[norm(act(x,a))] for x in L] for a in A]
    for X in I.combinations(range(64),f):
        if X in seen: continue
        O={tuple(sorted(p[i] for i in X)) for p in perm}; seen|=O; best=None
        for Y in O: # representative with many exchangeable neighbours; the first three sites count most
            Z={L[i] for i in Y}; g=[sym(Z,swap(0,1)),sym(Z,swap(1,2))]; tw=[0]+[int(sym(Z,swap(5+j,6+j))) for j in (1,2,3)]+[0]+[int(sym(Z,swap(2+j,3+j))) for j in (1,2)]
            sc=(2*sum(g)+sum(tw),g,tw)
            if best is None or sc>best[0]: best=(sc,sorted(back(x) for x in Z),g,tw)
        R.append(best[1:]+(len(O),))
    return R
if __name__=='__main__':
    import sys
    f=int(sys.argv[1]); R=orbits(f); print(len(R),sum(r[3] for r in R))
    for r in R: print(r[1],r[2],r[3])
