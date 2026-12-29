# graphs with at least 18 blocks.  At 18 blocks no edge meets B.  A graph with more blocks that had an edge meeting B would keep it after removing a block of B
# outside the edge; so by induction no edge meets B for any number >=18 of blocks, and A is one of the eight.  Then every block of B has t-1 sites (t>=2) and
# (Adj-I)m=(1+t)1 on A, |A|=2nu+2t, |B|=r(t-1)=2nu-2t.
import sys; sys.path.insert(0,"."); from fractions import Fraction as F
from siz import solve
from g1 import psd,mat
from g4 import parity
L=[eval(l) for l in open("GE5.txt") if l.strip()]; 
for k in (17,18,19):
    Z=[z for z in L if len(z[0])==k]; e=0
    for c,adj in Z:
        a=sum(1 for x in c if x>0); assert list(c)==[1]*a+[-1]*(k-a); e+=any(adj[i]>>a or i>=a and adj[i] for i in range(k))
    print("blocks",k,"graphs",len(Z),"with an edge that meets B:",e)
for c,adj in [z for z in L if len(z[0])==18]:
    a=sum(1 for x in c if x>0); M=[[(adj[i]>>j&1)-(i==j) for j in range(a)]+[-1] for i in range(a)]; R,p=solve(M)
    if a in p: print("A with",a,"blocks",adj[:a],": no solution of (Adj-I)m=1"); continue
    if len(p)<a:
        print("A with",a,"blocks",adj[:a],"free",[j for j in range(a) if j not in p],R); continue
    al=[-r[a] for r in R]; al=[x for x in al]; s=sum(al); print("A with",a,"blocks",adj[:a],"m/(1+t) =",[str(x) for x in al],"sum",s)
    if min(al)<=0: print("   not positive"); continue
    # s(1+t)-r(t-1)=4t  => r = s-4+(2s-4)/(t-1)
    q=2*s-4; res=[]
    for u in range(1,int(q)+1 if q>0 else 1):
        r=s-4+q/u; t=u+1; nu2=s*(1+t)-2*t
        if r.denominator==1 and r>=0: res.append((t,int(r),str(nu2/2)))
    print("   largest r",s-4+q,"blocks at most",a+s-4+q,"solutions (t,r,nu):",res)
