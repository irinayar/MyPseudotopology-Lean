# nu+1 nonzero reals x_a with x_a x_b = -1 mod mu (a != b, mu=nu-1), sum x^2/(nu^2+x^2)=1, sum x/(nu^2+x^2)=0.
# Exact search.  Three members of one sign exist (nu+1>=5).  x2=c12/x1 etc., so everything is rational times 1/x1.
import sys,time
from fractions import Fraction as F
def solve(nu):
    mu=nu-1; N2=nu*nu; X2=F((mu+1)**2*(5*mu-1),(mu-1)**2) if mu>1 else F(10**6)  # bound for x^2
    B=int(X2); sols=set(); cnt=0
    P=[e for e in range(mu-1,B+1,mu) if e>0]
    for i,a in enumerate(P):              # a=x1x2 <= b=x1x3 <= c=x2x3, x1<=x2<=x3 the three smallest of the sign
        for b in P[i:]:
            for c in P:
                if c<b: continue
                q=F(a*b,c)                # x1^2
                if F(b*b)/q>X2: continue
                ok=lambda e:(e*a/q+1)%mu==0 and (e*b/q+1)%mu==0
                E=[F(e) for e in range(b,int(B)+1) if (e+1)%mu==0 and F(e*e)/q<=X2 and ok(F(e))]
                M=[F(-e) for e in range(1,int(B)+1) if (1-e)%mu==0 and F(e*e)/q<=X2 and ok(F(-e))]
                C=E+M; base=[q,F(a),F(b)]  # value e means x=e/x1
                f=lambda e:(e*e/q)/(N2+e*e/q); g=lambda e:e/(N2+e*e/q)
                s=sum(map(f,base)); t=sum(map(g,base)); need=nu+1-3
                fs=[f(e) for e in C]; gs=[g(e) for e in C]
                comp=[[(C[u]*C[v]/q+1)%mu==0 for v in range(len(C))] for u in range(len(C))]
                order=sorted(range(len(C)),key=lambda u:fs[u])
                def rec(k0,left,s,t,ch):
                    nonlocal cnt; cnt+=1
                    if left==0:
                        if s==1 and t==0: sols.add(tuple(sorted([(v*v/q)*(1 if v>0 else -1) for v in base+[C[u] for u in ch]])))
                        return
                    for k in range(k0,len(order)):
                        u=order[k]
                        if s+left*fs[u]>1: break
                        if all(comp[u][v] for v in ch): rec(k if comp[u][u] else k+1,left-1,s+fs[u],t+gs[u],ch+[u])
                rec(0,need,s,t,[])
    return sols,cnt
for nu in map(int,sys.argv[1:]):
    t=time.time(); S,c=solve(nu); print("nu",nu,"n",4*nu,"solutions (signed squares)",[list(map(str,z)) for z in S],"nodes",c,round(time.time()-t,1),"s",flush=True)
