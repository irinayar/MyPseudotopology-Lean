# add to the test of six.py: the identities used for 4 | n
import runpy,io,contextlib
with contextlib.redirect_stdout(io.StringIO()): g=runpy.run_path("six.py")
F=g["F"];L=g["L"]
for n in (8,12,16,20,24,28):
    l=L[n]; X=list(l); s=len(X); T=F((n-1)*(n+4),n); W=[[sum(x[a]*x[b] for x in X) for b in range(n)] for a in range(n)]
    for a in range(n):
        assert sum(W[a])==0
        for b in range(n):
            if a!=b:
                assert W[a][b]>=n+4-s and W[a][b]<=s-n-4
                assert sum((1-l[x]*T)*x[a]*x[b] for x in X)==W[a][b]+1+F(4,n)
                for c in range(n):
                    if c not in (a,b): assert (W[a][b]+W[b][c]+W[a][c]+s)%4==0
    r=[sorted(W[a][b] for b in range(n) if b!=a) for a in range(n)]
    from collections import Counter
    print(n,s,Counter(tuple(sorted(Counter(z).items())) for z in r))
