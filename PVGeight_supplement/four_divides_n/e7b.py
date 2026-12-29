import sys,time
sys.argv=["x","0"]
exec(open("e7.py").read())
from collections import Counter
def farkas(C):
    a=len(C);b=len(C[0]);N=a+b
    for w in product(range(3),repeat=N):
        if not any(w): continue
        # sum w_r (2 m_r + 2 - row) = 0 ; all coefficients >=0 gives a contradiction
        co=[2*w[i]-sum(C[i][j]*w[a+j] for j in range(b)) for i in range(a)]+[2*w[a+j]-sum(C[i][j]*w[i] for i in range(a)) for j in range(b)]
        if all(c>=0 for c in co): return w
    return None
def feasible(C,m,v):
    a=len(C);b=len(C[0]); N=a+b; t=F(1,v)
    ys=[y for y in product((1,-1),repeat=N) if y[0]==1 and sum(p*q for p,q in zip(m,y))==0]
    return ys
allc={}
for v,mb in ((4,8),(5,7),(6,6),(7,5),(11,5)):
    t1=time.time(); cs=cands(F(1,2*v),mb); left=[]; cnt=Counter()
    for C in cs:
        z=solve(C)
        if z is None: cnt["no solution"]+=1; continue
        w=farkas(C) if len(C)+len(C[0])<=9 else None
        if w: cnt["positivity"]+=1; continue
        if z[1]: cnt["FAMILY"]+=1; left.append(("fam",z[1],C)); continue
        if not all(x>0 for x in z[0]): cnt["sign"]+=1; continue
        if not all(x.denominator==1 for x in z[0]): cnt["fraction"]+=1; continue
        m=list(map(int,z[0]))
        if sum(m)!=4*v: cnt["wrong n (%d)"%sum(m)]+=1; continue
        left.append((m,C,"balanced sign vectors up to sign:",len(feasible(C,m,v))))
    print(v,len(cs),dict(cnt),round(time.time()-t1,1),flush=True)
    for l in left: print("   ",l)
