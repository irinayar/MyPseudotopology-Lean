# exact table: for each of the 32 structures, largest 1/h over x not +-c. h from the closed formula
from fractions import Fraction as F
from collections import defaultdict
def run(f):
    K=sum((2*g-6)**2 for g in f); uc=F(35,2)-F(49*K,540)
    # states: (S,t,W,sum of x, x=c so far, x=-c so far)
    st={(0,0,0,0,True,True)}
    for g in f:
        cT=2*g-6; opt={(p+m,p-m,p==g and m==-(6-g),p==-g and m==6-g) for p in range(-g,g+1,2) for m in range(-(6-g),7-g,2)}
        st={(S+s*s,t+d,W+s*cT,z+s,a and i,b and j) for S,t,W,z,a,b in st for s,d,i,j in opt}
    vals=defaultdict(set)
    for S,t,W,z,a,b in st:
        if z==0 and not a and not b:
            h=F(35,2)-F(49*S,540)-(F(7*t,12)-F(49*W,540))**2/(1+uc); vals[1/h].add((S,abs(t),W if t>=0 else -W))
    top=sorted(vals,reverse=True)[:3]
    return K,uc/(1+uc),[(v,sorted(vals[v])) for v in top]
if __name__=="__main__":
    out=[]
    for a in range(7):
     for b in range(a+1):
      for c in range(b+1):
       for d in range(c+1):
        e=15-a-b-c-d
        if 0<=e<=d: out.append((a,b,c,d,e))
    print(len(out),"structures")
    for f in out:
        K,hc,top=run(f); print(f,K,[(str(v),round(float(v),4),w) for v,w in top],"<3/7" if top[0][0]<F(3,7) else "*** >=3/7",flush=True)
