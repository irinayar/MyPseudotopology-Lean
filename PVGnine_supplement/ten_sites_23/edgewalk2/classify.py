# Classify the 18-pattern vertex laws found by ends.py (ends_edges.json) up to permutations of the 10 sites,
# and up to permutations and the change of all signs (complement of every 5-set), and compare with the catalogue.
# Test: cheap invariants (block intersection sizes, pair and triple degrees) first, then an exact backtracking
# search for a permutation of the sites that maps one block set onto the other.
import itertools,json,sys
sys.path.insert(0,'.')
from itertools import combinations
V=list(combinations(range(10),5))
def masks(S): return [sum(1<<i for i in V[x]) for x in S]
def invariant(B):
    # multiset over blocks of the sorted list of intersection sizes with the other blocks, plus pair degrees
    bi=sorted(tuple(sorted(bin(a&b).count('1') for b in B if b!=a)) for a in B)
    pd=sorted(sum(1 for b in B if (b>>i)&1 and (b>>j)&1) for i in range(10) for j in range(i+1,10))
    tri=sorted(sum(1 for b in B if (b>>i)&1 and (b>>j)&1 and (b>>k)&1) for i,j,k in combinations(range(10),3))
    return (tuple(bi),tuple(pd),tuple(tri))
def iso(B1,B2):
    # exact test: find a permutation p of sites with {p(b)}=B2, by backtracking on sites with consistency checks
    S2=set(B2); n=10
    deg1=[sum((b>>i)&1 for b in B1) for i in range(n)]; deg2=[sum((b>>i)&1 for b in B2) for i in range(n)]
    pd1=[[sum(1 for b in B1 if (b>>i)&1 and (b>>j)&1) for j in range(n)] for i in range(n)]
    pd2=[[sum(1 for b in B2 if (b>>i)&1 and (b>>j)&1) for j in range(n)] for i in range(n)]
    prof1=[sorted(pd1[i]) for i in range(n)]; prof2=[sorted(pd2[i]) for i in range(n)]
    p=[-1]*n; used=[False]*n
    td1={}; td2={}
    for B,td in ((B1,td1),(B2,td2)):
        for b in B:
            s=[i for i in range(n) if (b>>i)&1]
            for t in combinations(s,3): td[frozenset(t)]=td.get(frozenset(t),0)+1
    def ok(k):
        i=k; pi=p[i]
        for j in range(k):
            if pd1[i][j]!=pd2[pi][p[j]]: return False
        for j,l in combinations(range(k),2):
            if td1.get(frozenset((i,j,l)),0)!=td2.get(frozenset((pi,p[j],p[l])),0): return False
        # blocks of B1 inside the first k+1 sites must map onto blocks of B2
        m=(1<<(k+1))-1
        for b in B1:
            if b&~m==0 and (b>>k)&1 and sum(1<<p[t] for t in range(k+1) if (b>>t)&1) not in S2: return False
        return True
    def rec(k):
        if k==n:
            return all(sum(1<<p[i] for i in range(n) if (b>>i)&1) in S2 for b in B1)
        for c in range(n):
            if not used[c] and deg2[c]==deg1[k] and prof2[c]==prof1[k]:
                p[k]=c
                if ok(k):
                    used[c]=True
                    if rec(k+1): return True
                    used[c]=False
        p[k]=-1; return False
    return rec(0)
def comp(B): return [1023^b for b in B]
if __name__=='__main__':
    res=json.load(open('ends_edges.json'))
    cat=json.load(open('vert_1.json'))+json.load(open('vert_2.json'))
    ends=[e['end'] for e in res['edges']]
    E=[masks(e) for e in ends]; C=[masks(c) for c in cat]
    out={}
    for name,withsign in (('perm',False),('perm+sign',True)):
        def eq(a,b):
            if len(a)!=len(b): return False
            if invariant(a)==invariant(b) and iso(a,b): return True
            return withsign and invariant(comp(a))==invariant(b) and iso(comp(a),b)
        reps=[];cls=[]
        for k,e in enumerate(E):
            for r,ri in enumerate(reps):
                if eq(e,E[ri]): cls.append(r); break
            else: reps.append(k); cls.append(len(reps)-1)
        new=[ri for ri in reps if not any(eq(E[ri],c) for c in C)]
        match={ri:[ci for ci,c in enumerate(C) if eq(E[ri],c)] for ri in reps}
        print(name,'classes',len(reps),'sizes',[cls.count(r) for r in range(len(reps))],'not in catalogue',len(new),flush=True)
        print(' catalogue matches',{str(ri):match[ri] for ri in reps},flush=True)
        out[name]={'reps':[ends[ri] for ri in reps],'class_of_edge':cls,'new':[ends[ri] for ri in new]}
    json.dump(out,open('classes_out.json','w'))
    json.dump(out['perm+sign']['new'],open('T18new.json','w'))
