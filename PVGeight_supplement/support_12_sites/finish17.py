"""Exact end of the argument: sums of contributions, and the singular systems of the second program."""
import pickle, itertools
from fractions import Fraction as F
import sympy
S=set(); 
for q in range(10):
    for r in pickle.load(open(f"comp_{q}.pkl","rb")): S.add((r[1],r[0]))
E=sorted({e for e,n in S}); print("shapes",len(S),"different contributions",len(E))
for T in (4,7):
    best=[]
    for k in range(1,5):
        for c in itertools.combinations_with_replacement(E,k):
            if k*E[0]<=T: best.append((abs(sum(c)-T),[str(x) for x in c]))
    best.sort(key=lambda z:z[0]); print("target",T,"exact hits",sum(b[0]==0 for b in best),"closest",float(best[0][0]),best[0][1],"max number of parts",int(F(T)/E[0]))
N=[]
for q in range(12): N+=pickle.load(open(f"chk_{q}.pkl","rb"))[1]
inc=neg=big=left=uniq=0
def rat(W,a):
    b=len(a); M=[[F(W[i][j],6)+(1-F(a[i],36) if i==j else 0) for j in range(b)]+[3*(1-F(a[i],6))] for i in range(b)]; r=0; piv=[]
    for c in range(b):
        q=next((x for x in range(r,b) if M[x][c]!=0),None)
        if q is None: continue
        M[r],M[q]=M[q],M[r]; f=M[r][c]; M[r]=[x/f for x in M[r]]
        for x in range(b):
            if x!=r and M[x][c]!=0: f=M[x][c]; M[x]=[u-f*v for u,v in zip(M[x],M[r])]
        piv.append(c); r+=1
    return M,r,piv
rest=[]
for W,a in N:
    b=len(a); M,r,piv=rat(W,a)
    if any(M[x][b]!=0 for x in range(r,b)): inc+=1; continue
    p=[F(0)]*b
    for x,c in enumerate(piv): p[c]=M[x][b]
    d=[sum(W[i])+a[i] for i in range(b)]
    if sum((d[i]-1)*p[i] for i in range(b))>7: big+=1; continue
    fr=[c for c in range(b) if c not in piv]
    # a coordinate that is the same in all solutions and not positive excludes a positive solution
    if any(all(M[x][f]==0 for f in fr) and M[x][b]<=0 for x in range(r)): neg+=1; continue
    rest.append((W,a,r))
print("singular systems",len(N),"no solution",inc,"contribution > 7",big,"fixed coordinate <= 0",neg,"left",len(rest))
for x in rest[:10]: print(x)
# the remaining ones: rank b-1, so the solutions are p = p0 + t*v; exact interval of t with all coordinates > 0
bad=0
for W,a,r in rest:
    b=len(a); M,r,piv=rat(W,a); fr=[c for c in range(b) if c not in piv]; assert len(fr)==1
    f=fr[0]; lo,hi=F(0),None
    for x in range(r):
        c,v=M[x][b],-M[x][f]      # coordinate = c + v t > 0
        if v>0: lo=max(lo,-c/v)
        elif v<0: hi=-c/v if hi is None else min(hi,-c/v)
        else: assert c>0
    if hi is None or lo<hi: bad+=1; print("POSITIVE FAMILY",W,a,lo,hi)
print("one-parameter families",len(rest),"with a positive solution",bad)
