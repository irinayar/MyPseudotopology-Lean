from fractions import Fraction as F
from math import floor,ceil
import json,time,pathlib,sys
t=time.time(); bases=tuple(map(int,sys.argv[1:4])) if len(sys.argv)>3 else (2,3,5)
end=int(sys.argv[4]) if len(sys.argv)>4 else 400
def logint(p):
 z=F(p-1,p+1);s=sum((2*z**(2*j+1)/ (2*j+1) for j in range(200)),F(0));r=2*z**401/(401*(1-z*z));return s,s+r
logs={p:logint(p) for p in bases}
events={}
for i,p in enumerate(bases):
 for factor,kind in [(F(1),'n'),(F(2,3),'m')]:
  for k in range(1,3000):
   lo,hi=(factor*k*x for x in logs[p])
   if lo>=end:break
   if hi>2:events.setdefault((p,factor*k),[]).append((i,kind,k))
ev=sorted([(q*logs[p][0],q*logs[p][1],act) for (p,q),act in events.items()])
assert all(ev[j][1]<ev[j+1][0] for j in range(len(ev)-1))
def near(num,den):return (2*num+den)//(2*den)
def lattice(P,e):
 a,b,c=P;v=(a*c,0);w=(-a*((b*pow(a,-1,c))%c),b)
 def dot(v,w):return v[0]*w[0]+v[1]*w[1]
 for _ in range(3000):
  if dot(w,w)<dot(v,v):v,w=w,v
  q=near(dot(v,w),dot(v,v))
  if not q:break
  w=(w[0]-q*v[0],w[1]-q*v[1])
 else:raise RuntimeError('reduction limit')
 # cyclic bounds for M1,M2; x=a*M1, y=b*M2
 xlo=-F(a*c,bases[1]**e[1]);xhi=F(a*b,bases[2]**e[2])
 ylo=-F(a*b,bases[2]**e[2]);yhi=F(b*c,bases[0]**e[0])
 det=v[0]*w[1]-v[1]*w[0];assert det!=0
 co=[((x*w[1]-y*w[0])/det,(v[0]*y-v[1]*x)/det) for x in (xlo,xhi) for y in (ylo,yhi)]
 ranges=[range(ceil(min(q[i] for q in co)),floor(max(q[i] for q in co))+1) for i in (0,1)]
 count=0
 for j in ranges[0]:
  for k in ranges[1]:
   x=j*v[0]+k*w[0];y=j*v[1]+k*w[1]
   if not (xlo<x<xhi and ylo<y<yhi):continue
   assert x%a==0 and y%b==0 and (x+y)%c==0
   M=(x//a,y//b,-(x+y)//c)
   if M==(0,0,0):continue
   if not (-F(b,bases[0]**e[0])<M[2]<F(a,bases[1]**e[1])):continue
   assert sum(M[i]*P[i] for i in range(3))==0
   count+=1
 return count
n=[floor(F(2)/sum(logs[p],F(0))*2) for p in bases]
m=[floor(F(3)/sum(logs[p],F(0))*2) for p in bases]
edges=[(F(2),F(2),[])]+ev+[(F(end),F(end),[])]
integrals=[[F(0),F(0)] for _ in range(3)]; cells=0;maxcount=0
for j in range(len(edges)-1):
 lo,hi,act=edges[j]
 for i,kind,k in act:(n if kind=='n' else m)[i]=k
 P=[p**k for p,k in zip(bases,n)];e=[m[i]+1-n[i] for i in range(3)]
 count=lattice(P,e);maxcount=max(maxcount,count)
 h=[F(1,p**(m[i]+1)) for i,p in enumerate(bases)]
 expected=P[0]*P[1]*P[2]*sum((h[i]*h[k] for i,k in [(0,1),(0,2),(1,2)]),F(0))
 length=(edges[j+1][0]-hi,edges[j+1][1]-lo)
 assert length[0]>0
 for s,value in zip(integrals,[int(count>0),count,expected]):
  for z in (0,1):s[z]+=value*length[z]
 cells+=1
out={'bases':bases,'range':[2,end],'pieces':cells,'max_count':maxcount,'seconds':time.time()-t,'means':{key:[float(x/(end-2)) for x in val] for key,val in zip(['share','count','E'],integrals)},'bound_widths':[float((v[1]-v[0])/(end-2)) for v in integrals]}
pathlib.Path('tmp/critical_iv_'+''.join(map(str,bases))+'_'+str(end)+'.json').write_text(json.dumps(out,indent=2));print(json.dumps(out,indent=2))
