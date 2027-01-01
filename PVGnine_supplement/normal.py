"""Generators of the normalizer of a permutation group given by groups.py: maps f of the sites with f(x g)=f(x) a(g) for an automorphism a."""
def normalizer(g,ch,auts):
    pr=g.perms(ch); n=len(pr[0]); N=g.n
    stab=[frozenset(k for k in range(N) if pr[k][x]==x) for x in range(n)]
    orb=[]; seen=set()
    for x in range(n):
        if x not in seen: o=sorted({pr[k][x] for k in range(N)}); orb.append(o); seen|=set(o)
    num={x:i for i,o in enumerate(orb) for x in o}
    def put(f,x,y,a):
        for k in range(N): f[pr[k][x]]=pr[a[k]][y]
    gens=[]; I=list(range(N))
    for i,o in enumerate(orb):
        for j in range(i,len(orb)):
            for y in orb[j]:
                if len(orb[j])==len(o) and stab[y]==stab[o[0]]:
                    f=list(range(n)); put(f,o[0],y,I)
                    if j>i: put(f,y,o[0],I)
                    gens.append(tuple(f))
    for a in auts:
        used=set(); f=[None]*n; ok=True
        for o in orb:
            t=frozenset(a[k] for k in stab[o[0]]); y=next((y for y in range(n) if num[y] not in used and stab[y]==t),None)
            if y is None: ok=False; break
            used.add(num[y]); put(f,o[0],y,a)
        if ok: gens.append(tuple(f))
    gens=sorted({f for f in gens if f!=tuple(range(n))}); S=set(pr)
    for f in gens:
        inv=[0]*n
        for i,c in enumerate(f): inv[c]=i
        assert sorted(f)==list(range(n)) and all(tuple(f[p[inv[x]]] for x in range(n)) in S for p in pr)
    return gens
