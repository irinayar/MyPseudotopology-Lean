# Possible numbers of patterns of a boundary law: exact check of the numbers stated in the article.
# A pattern is a 0/1 word with n/2 ones.  Weights w>=0 give a boundary law (after division by their sum) if and only if
# sum_x w_x x_i x_j is the same for all pairs i<j.  Integer arithmetic only.  Input: pattern_numbers.json (found by pattern_numbers_search.py).
import json,itertools,time
from math import comb
t0=time.time(); D=json.load(open('pattern_numbers.json'))
def good(n,W):
    prs=[sum(w for x,w in W if x[i]=='1'==x[j]) for i,j in itertools.combinations(range(n),2)]
    return len({x for x,w in W})==len(W) and all(len(x)==n and x.count('1')==n//2 and w>0 for x,w in W) and len(set(prs))==1
# ---- (a) six sites, complete.  One pattern from each of the 10 classes, d = difference of the two probabilities times 10.
n=6; X=[tuple(1 if i in c else -1 for i in range(6)) for c in itertools.combinations(range(6),3) if 0 in c]
def det(M):
    M=[r[:] for r in M]; p=1; s=1; m=len(M)
    for k in range(m-1):
        q=next((i for i in range(k,m) if M[i][k]),None)
        if q is None: return 0
        if q!=k: M[k],M[q]=M[q],M[k]; s=-s
        for i in range(k+1,m):
            for j in range(k+1,m): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//p
        p=M[k][k]
    return s*M[m-1][m-1]
dot=lambda u,v:sum(a*b for a,b in zip(u,v))
eq=[[x[i]*x[j] for x in X] for i,j in itertools.combinations(range(6),2)]
G=[[sum(r[a]*r[b] for r in eq) for b in range(10)] for a in range(10)]
print('6 sites: the equations for the 10 classes are independent:',det(G)!=0)
corners=[];bad=0;systems=0
for f in range(0,7):
    for F in itertools.combinations(range(10),f):
        g=[[dot(X[a],X[b]) for b in F] for a in F]; d=det(g) if f else 1
        if d==0: continue
        R=[k for k in range(10) if k not in F]
        for s in itertools.product((1,-1),repeat=len(R)):
            r=[sum(e*X[k][i] for e,k in zip(s,R)) for i in range(6)]; systems+=1
            # solve sum_F d_a X_a = -r by Cramer's rule for the normal equations, then test the equations
            h=[-dot(X[a],r) for a in F]; z=[det([[h[i] if j==c else g[i][j] for j in range(f)] for i in range(f)]) for c in range(f)] if f else []
            if any(sum(z[c]*X[a][i] for c,a in enumerate(F))!=-d*r[i] for i in range(6)): continue
            if f==0: corners.append(dict(zip(R,s)))
            elif all(abs(c)<abs(d) for c in z): bad+=1
print('  systems',systems,'; corners with all d=+-1:',len(corners),'; other corners:',bad)
U=[frozenset((k,e) for k,e in c.items()) for c in corners]; S={frozenset()}
for u in U: S|={a|u for a in S}
S.discard(frozenset()); print('  possible numbers of patterns on 6 sites:',sorted({len(a) for a in S}),'; supports:',{k:sum(len(a)==k for a in S) for k in sorted({len(a) for a in S})})
# ---- (b) examples for 8 and 10 sites
for n in (8,10):
    L=D['laws'][str(n)]; assert all(len(W)==int(k) and good(n,W) for k,W in L.items()); print(n,'sites: laws with',sorted(map(int,L)),'patterns checked')
# ---- (c) n(n-1)/2 patterns with independent equations and positive weights: then every larger number occurs
def exact(B):
    N=len(B); M=[r+[1] for r in B]; prev=1
    for k in range(N):
        p=next((i for i in range(k,N) if M[i][k]),None)
        if p is None: return False
        M[k],M[p]=M[p],M[k]; R=M[k]; a=R[k]
        for i in range(N):
            if i!=k: Q=M[i]; c=Q[k]; M[i]=[0]*(k+1)+[(a*Q[j]-c*R[j])//prev for j in range(k+1,N+1)]
        prev=a
    return all(M[i][N]*prev>0 for i in range(N))
for n in range(8,25,2):
    P=D['independent'][str(n)]; N=n*(n-1)//2
    ok=len(set(P))==N and all(len(x)==n and x.count('1')==n//2 for x in P) and exact([[int(x[i]=='1'==x[j]) for x in P] for i,j in itertools.combinations(range(n),2)])
    print(n,'sites:',N,'independent patterns with positive weights:',ok,'; so all numbers from',N,'to',comb(n,n//2),flush=True)
import sys; print('seconds',round(time.time()-t0),file=sys.stderr)
