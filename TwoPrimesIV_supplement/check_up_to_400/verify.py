from fractions import Fraction as F
from collections import Counter
S=10**60
def log_interval(p):
    z=F(p-1,p+1); q=z; lo=0; N=300
    for j in range(N):
        t=2*q/(2*j+1); lo+=S*t.numerator//t.denominator; q*=z*z
    tail=2*q/((2*N+1)*(1-z*z))
    return lo,lo+N+(S*tail.numerator+tail.denominator-1)//tail.denominator
LOG={p:log_interval(p) for p in [2,3,5,7]}
def dot(u,v):return sum(x*y for x,y in zip(u,v))
def det(u,v):return u[0]*v[1]-u[1]*v[0]
def reduce2(u,v):
    while True:
        if dot(v,v)<dot(u,u):u,v=v,u
        d=dot(u,u); q=(2*dot(u,v)+d)//(2*d)
        if q==0:return u,v
        w=tuple(b-q*a for a,b in zip(u,v))
        if dot(w,w)>=dot(v,v):return u,v
        v=w
def count(ps,ns,ms):
    P=[p**n for p,n in zip(ps,ns)]; D=[p**(m+1) for p,m in zip(ps,ms)]; A,B,C=P; H=A*B*C
    r=(-C*pow(B,-1,A))%A if A>1 else 0
    u,v=reduce2((-C,r*B),(0,A*B)); d=abs(det(u,v)); assert d==H
    R=H//min(D); ca=R*(abs(v[0])+abs(v[1]))//d; cb=R*(abs(u[0])+abs(u[1]))//d
    k=0
    for a in range(-ca,ca+1):
      for b in range(-cb,cb+1):
        if not (a or b):continue
        x=a*u[0]+b*v[0];y=a*u[1]+b*v[1]
        if -H<x*D[1] and x*D[0]<H and -H<y*D[2] and y*D[0]<H and -H<(y-x)*D[2] and (y-x)*D[1]<H:k+=1
    E=sum(F(H,D[i]*D[j]) for i,j in [(0,1),(0,2),(1,2)])
    return k,E
def run(ps,end,start=2):
    events={}
    for i,p in enumerate(ps):
        for typ,factor in [(0,3),(1,2)]:
            j=1
            while True:
                l,h=LOG[p]; low=j*factor*l//3; high=(j*factor*h+2)//3
                if low>=end*S:break
                assert high<end*S
                key=p**(factor*j)
                if key not in events:events[key]=[low,high,[]]
                assert events[key][:2]==[low,high]
                events[key][2].append((i,typ,j));j+=1
    ns=[0]*3;ms=[0]*3; prev=(start*S,start*S)
    sums=[[0,0] for _ in range(3)];hist=Counter();early=0;pieces=0
    def add(stop):
        nonlocal pieces,early
        dlo=stop[0]-prev[1];dhi=stop[1]-prev[0];assert dlo>0
        k,E=count(ps,ns,ms);pieces+=1;hist[k]+=1
        if any(m<=n for n,m in zip(ns,ms)):early+=k
        for acc,t in zip(sums,[F(int(k>0)),F(k),E]):
            acc[0]+=t.numerator*dlo//t.denominator;acc[1]+=(t.numerator*dhi+t.denominator-1)//t.denominator
    for key,(low,high,updates) in sorted(events.items()):
        if high<=start*S:pass
        else:
            assert low>start*S;add((low,high));prev=(low,high)
        for i,typ,j in updates:(ns if typ==0 else ms)[i]=j
    add((end*S,end*S))
    vals=[[(pair[0]*10**15)//(S*(end-start)),(pair[1]*10**15+S*(end-start)-1)//(S*(end-start))] for pair in sums]
    print(ps,start,end,'pieces',pieces,'hist',dict(sorted(hist.items())),'early_count',early,'share/mean/E enclosures',vals,flush=True)
if __name__=='__main__':
    for p in [(2,3,5),(3,5,7),(2,5,7)]:run(p,400)
