"""2-groups acting on 18 sites such that every element except the identity moves at least twelve sites, up to names of the sites."""
import sys
from itertools import product,combinations
from collections import Counter
def closure(gens,mul,e):
    S={e}; fr=[e]
    while fr:
        n=[]
        for a in fr:
            for g in gens:
                b=mul(a,g)
                if b not in S: S.add(b); n.append(b)
        fr=n
    return S
pm=lambda p,q:tuple(q[i] for i in p)
def direct(G,H):
    n=len(G[0]); return [g+tuple(n+i for i in h) for g in G for h in H]
def perm(gens): return sorted(closure(gens,pm,tuple(range(len(gens[0])))))
def semi(n,r):   # a^n=1, b^2=1, bab=a^r on 2n points (regular)
    el=[(i,j) for i in range(n) for j in (0,1)]; ix={x:k for k,x in enumerate(el)}
    m=lambda x,y:((x[0]+(r if x[1] else 1)*y[0])%n,x[1]^y[1]) if x[1] else ((x[0]+y[0])%n,y[1])
    return [tuple(ix[m(x,y)] for x in el) for y in el]
def table(el,m):
    ix={x:k for k,x in enumerate(el)}; return [tuple(ix[m(x,y)] for x in el) for y in el]
def C(n): return [tuple((i+k)%n for i in range(n)) for k in range(n)]
def dic(n):      # a^(2n)=1, b^2=a^n, b^-1 a b=a^-1
    el=[(i,j) for i in range(2*n) for j in (0,1)]
    def m(x,y):
        a=(x[0]+(-y[0] if x[1] else y[0]))%(2*n)
        return ((a+n)%(2*n),0) if x[1] and y[1] else (a,x[1]^y[1])
    return table(el,m)
def c4c4():
    el=[(i,j) for i in range(4) for j in range(4)]
    return table(el,lambda x,y:((x[0]+(-y[0] if x[1]%2 else y[0]))%4,(x[1]+y[1])%4))
def c22c4():     # (C2 x C2) : C4, the generator exchanges the two factors
    el=[(i,j,k) for i in (0,1) for j in (0,1) for k in range(4)]
    return table(el,lambda x,y:(x[0]^(y[1] if x[2]%2 else y[0]),x[1]^(y[0] if x[2]%2 else y[1]),(x[2]+y[2])%4))
def pauli():     # i^a X^b Z^c
    el=[(a,b,c) for a in range(4) for b in (0,1) for c in (0,1)]
    return table(el,lambda x,y:((x[0]+y[0]+2*x[2]*y[1])%4,x[1]^y[1],x[2]^y[2]))
G4={'C4':C(4),'C2^2':direct(C(2),C(2))}
G8={'C8':C(8),'C4xC2':direct(C(4),C(2)),'C2^3':direct(direct(C(2),C(2)),C(2)),'D4':semi(4,3),'Q8':dic(2)}
G16={'C16':C(16),'C8xC2':direct(C(8),C(2)),'C4xC4':direct(C(4),C(4)),'C4xC2^2':direct(C(4),G4['C2^2']),'C2^4':direct(G8['C2^3'],C(2)),
 'D8':semi(8,7),'SD16':semi(8,3),'M16':semi(8,5),'Q16':dic(4),'D4xC2':direct(G8['D4'],C(2)),'Q8xC2':direct(G8['Q8'],C(2)),'C4:C4':c4c4(),'C2^2:C4':c22c4(),'D4oC4':pauli()}
class Grp:
    def __init__(s,els):
        s.p=sorted(els); s.n=len(els); ix={x:i for i,x in enumerate(s.p)}; assert len(ix)==s.n
        s.m=[[ix[pm(a,b)] for b in s.p] for a in s.p]; s.e=ix[tuple(range(len(s.p[0])))]
        s.inv=[next(j for j in range(s.n) if s.m[i][j]==s.e) for i in range(s.n)]
        mul=lambda a,b:s.m[a][b]
        subs={frozenset([s.e])}; fr=list(subs)
        while fr:
            n=[]
            for H in fr:
                for g in range(s.n):
                    if g not in H:
                        K=frozenset(closure(list(H)+[g],mul,s.e))
                        if K not in subs: subs.add(K); n.append(K)
            fr=n
        s.subs=subs; conj=lambda H,g:frozenset(s.m[s.m[s.inv[g]][h]][g] for h in H)
        s.cl=[]; X=set(subs)
        while X:
            H=next(iter(X)); o={conj(H,g) for g in range(s.n)}; X-=o; s.cl.append(min(o,key=sorted))
        s.cl.sort(key=lambda H:(-len(H),sorted(H)))
        s.fix=[]   # number of fixed cosets of every element
        s.cos=[]
        for H in s.cl:
            co=[]; seen={}
            for g in range(s.n):
                if g in seen: continue
                for h in H: seen[s.m[h][g]]=len(co)
                co.append(g)
            act=[[seen[s.m[c][g]] for c in co] for g in range(s.n)]
            s.cos.append(act); s.fix.append([sum(a[i]==i for i in range(len(co))) for a in act])
        s.gen=s.gens()
    def order(s,g):
        o=1;x=g
        while x!=s.e: x=s.m[x][g]; o+=1
        return o
    def gens(s):
        mul=lambda a,b:s.m[a][b]
        for k in range(1,5):
            for c in combinations(range(s.n),k):
                if len(closure(c,mul,s.e))==s.n: return c
    def auts(s):
        "all automorphisms as lists"
        o=[s.order(g) for g in range(s.n)]; out=[]
        for im in product(*[[h for h in range(s.n) if o[h]==o[g]] for g in s.gen]):
            f={s.e:s.e}; fr=[s.e]; ok=True
            while fr and ok:
                n=[]
                for a in fr:
                    for g,h in zip(s.gen,im):
                        b=s.m[a][g]; c=s.m[f[a]][h]
                        if b in f:
                            if f[b]!=c: ok=False;break
                        else: f[b]=c; n.append(b)
                    if not ok: break
                fr=n
            if ok and len(set(f.values()))==s.n: out.append([f[i] for i in range(s.n)])
        return out
    def actions(s,deg,mx):
        "multisets of transitive actions with the given degree; every element except the identity fixes at most mx sites"
        L=len(s.cl); d=[s.n//len(H) for H in s.cl]; out=[]
        def rec(i,left,fx,ch):
            if left==0: out.append(tuple(ch)); return
            if i==L: return
            rec(i+1,left,fx,ch)
            if d[i]<=left:
                f=[a+b for a,b in zip(fx,s.fix[i])]
                if all(f[g]<=mx for g in range(s.n) if g!=s.e): rec(i,left-d[i],f,ch+[i])
        rec(0,deg,[0]*s.n,[])
        # up to automorphisms: image of a subgroup class
        A=s.auts(); where={}
        conj=lambda H,g:frozenset(s.m[s.m[s.inv[g]][h]][g] for h in H)
        for i,H in enumerate(s.cl):
            for g in range(s.n): where[conj(H,g)]=i
        maps={tuple(where[frozenset(a[h] for h in H)] for H in s.cl) for a in A}
        X=set(out); reps=[]
        while X:
            x=next(iter(X)); o={tuple(sorted(mp[i] for i in x)) for mp in maps}; X-=o; reps.append(min(o))
        return sorted(reps),len(A)
    def perms(s,ch):
        "the permutations of the sites"
        R=[]
        for g in range(s.n):
            p=[];b=0
            for i in ch: a=s.cos[i][g]; p+= [b+t for t in a]; b+=len(a)
            R.append(tuple(p))
        return R
if __name__=='__main__':
    for name,T in (('order 4',G4),('order 8',G8),('order 16',G16)):
        tot=0
        for nm,els in T.items():
            g=Grp(els); r,a=g.actions(18,6); tot+=len(r)
            print(name,nm,'elements by order',dict(Counter(g.order(x) for x in range(g.n))),'automorphisms',a,'subgroup classes',len(g.cl),'actions',len(r),Counter(tuple(g.n//len(g.cl[i]) for i in x) for x in r).most_common(6) if len(r)<400 else '',flush=True)
        print(name,'actions together',tot,flush=True)
