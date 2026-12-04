from decimal import Decimal as D, localcontext
from math import isqrt
import sys

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def egcd(a,b):
    x,y=1,0
    while b:
        q,a,b=a//b,b,a%b
        x,y=y,x-q*y
    return x

def minrel(P):
    A,B,C=P
    x=egcd(A,B); y=(1-A*x)//B
    v=(B,-A,0); u=(-C*x,-C*y,1)
    # Exact nearest-plane reduction; ties toward zero.
    while True:
        if dot(u,u)<dot(v,v): v,u=u,v
        n=dot(v,v); t=dot(v,u)
        if 2*abs(t)<=n: break
        q=(2*abs(t)+n)//(2*n)*(1 if t>0 else -1)
        u=tuple(a-q*b for a,b in zip(u,v))
    det=dot(v,v)*dot(u,u)-dot(v,u)**2
    H=max(map(abs,v)); j=max(range(3),key=lambda j:abs(v[j]))
    if v[j]<0: v=tuple(-x for x in v)
    V=v[j]; maxb=isqrt(3*H*H*dot(v,v)//det)
    assert maxb<=2
    for b in range(-maxb,maxb+1):
        lo=-((H+b*u[j])//V); hi=(H-b*u[j])//V
        for a in range(lo,hi+1):
            if a or b:
                H=min(H,max(abs(a*x+b*y) for x,y in zip(v,u)))
    return H

def rows(bases,precision):
    with localcontext() as ctx:
        ctx.prec=precision
        L=[D(p).ln() for p in bases]; n=[0]*3; P=[1]*3; nextp=list(bases); start=D(0); result=[]
        while start<2000:
            j=min(range(3),key=nextp.__getitem__); end=(n[j]+1)*L[j]
            if end>5:
                h=minrel(P)
                result.append((start,min(end,D(2000)),h))
            P[j]=nextp[j]; nextp[j]*=bases[j]; n[j]+=1; start=end
        return result

def stats(data,precision,clip):
    with localcontext() as ctx:
        ctx.prec=precision
        if clip: data=[(max(a,D(5)),b,h) for a,b,h in data]
        else: data=[(a,b,h) for a,b,h in data if a>5]
        lines=[]; raw=[]
        for delta in map(D,('0.5','0.2','0.1','0.05')):
            total=D(0); free=[]; last=data[0][0]
            for a,b,h in data:
                low=max(a,2*(D(h)/delta).ln())
                if low<b:
                    if low>last: free.append((last,low))
                    total+=b-low; last=b
            if last<data[-1][1]: free.append((last,data[-1][1]))
            assert all(b<2000 for a,b in free if 125<=a<1000)
            theta=[max(((b-a)/a for a,b in free if lo<=a<2*lo),default=D(0)) for lo in (125,250,500)]
            part=total/(data[-1][1]-data[0][0]); lines.append(f'{delta:.2f} {part:.4f} '+ ' '.join(f'{x:.3f}' for x in theta)); raw.append((part,*theta))
        return len(data),lines,raw,data[0][0]

if __name__=='__main__':
    for bases in ((2,3,5),(3,5,7),(2,5,7)):
        # independently re-evaluate the statistics at two precisions, reusing exact H values
        d=rows(bases,90)
        r=stats(d,60,False); s=stats(d,90,False); c=stats(d,90,True)
        assert r[:2]==s[:2]
        print(bases, 'stretches',s[0],'first start',s[3],flush=True)
        for line,raw in zip(s[1],s[2]): print(line,' | ',' '.join(f'{x:.12f}' for x in raw),flush=True)
        print('literal clipped [5,2000]:',c[0],*c[1],sep='\n',flush=True)
