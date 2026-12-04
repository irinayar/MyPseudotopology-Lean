from functools import lru_cache
from itertools import combinations
from random import Random

# Exact rational surrogate: weights are integers / 8.  These are not asserted
# to be logarithmic valuations of integer bases.  The proof applies to both.
rng = Random(20261203)
cases = interval_runs = threshold_runs = stable_states = drops = 0
for _ in range(192):
    n = rng.randrange(3,7)
    d = rng.randrange(2,5)
    v = [tuple(rng.randrange(4) for _ in range(d)) for i in range(n)]
    if any(not any(a) for a in v) or any(min(a[j] for a in v) for j in range(d)):
        continue
    cases += 1
    N = (1<<n)-1
    @lru_cache(None)
    def vec(a):
        return tuple(min(v[i][j] for i in range(n) if a>>i&1) for j in range(d))
    def good(a): return not any(vec(a))
    def c(a,b): return sum(max(x,y) for x,y in zip(vec(a),vec(b)))
    @lru_cache(None)
    def opt(a):
        if a&(a-1)==0: return 0
        b = (a-1)&a
        z = []
        while b:
            if b & (a&-a): z.append(max(opt(b),opt(a^b),c(b,a^b)))
            b=(b-1)&a
        return min(z)
    target=min(opt(a) for a in range(1,N+1) if good(a))
    init=tuple(1<<i for i in range(n))
    def join(p,a,b): return tuple(sorted([x for x in p if x not in (a,b)]+[a|b]))
    @lru_cache(None)
    def partitions(a):
        if not a: return ((),)
        p=[]; b=a
        while b:
            if b&(a&-a):
                p.extend(tuple(sorted((b,)+q)) for q in partitions(a^b))
            b=(b-1)&a
        return tuple(p)
    assert max(min(c(a,b) for a,b in combinations(p,2)) for p in partitions(N) if not any(map(good,p)))==target
    p=init; peak=0; costs=[]
    while not any(map(good,p)):
        a,b=min(combinations(p,2),key=lambda ab:(c(*ab),ab))
        z=c(a,b); costs.append(z); peak=max(peak,z);p=join(p,a,b)
    assert peak==target
    drops += any(x>y for x,y in zip(costs,costs[1:]))
    # All possible maximal terminal partitions for a threshold, continuing
    # even after good clusters, must be identical.
    for t in range(0, 3*d+1):
        @lru_cache(None)
        def terminal(p):
            moves=[join(p,a,b) for a,b in combinations(p,2) if c(a,b)<=t]
            if not moves: return frozenset([p])
            return frozenset(q for m in moves for q in terminal(m))
        endings=terminal(init)
        assert len(endings)==1
        q=next(iter(endings)); assert any(map(good,q))==(target<=t)
        threshold_runs+=1; stable_states+=terminal.cache_info().currsize
    for i in range(3):
        p=init; L=U=cost=0
        while not any(map(good,p)):
            pairs=[]
            for a,b in combinations(p,2):
                # Costs scaled by 8 again: error width 4 (1/16 original units).
                exact=8*c(a,b); shift=rng.randrange(5)
                pairs.append((exact-shift,exact+4-shift,a,b))
            L=max(L,min(x[0] for x in pairs)); u,a,b=min((x[1],x[2],x[3]) for x in pairs)
            U=max(U,u);cost=max(cost,8*c(a,b));p=join(p,a,b)
        assert L<=8*target<=cost<=U<=L+4
        interval_runs+=1
print(f'{cases=}; {threshold_runs=}; {stable_states=}; {interval_runs=}; {drops=}; PASS')
