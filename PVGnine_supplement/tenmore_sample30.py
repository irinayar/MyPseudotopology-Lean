"""Test functions for a random sample of 60 of the block matrices for 30 sites. Floating-point numbers, not a proof.
usage: python tenmore_sample30.py      needs tensecond30.json (python tensecond.py 30 4 1e11 -)
Only matrices with less than 1.5 million vectors of group sums, before the condition that the sum is 0, are in the sample."""
import json,random,time
import tenmore_tests as T
A=json.load(open('tensecond30.json'))
def number(st):
    r=1
    for g in T.groups(st): r*=sum(st[1][a][1] for a in g)+1
    return r
N=[number(s) for s in A]; q=sorted(N); small=[i for i in range(len(A)) if N[i]<1.5e6]
print('block matrices',len(A),'; number of vectors: median',q[len(q)//2],', largest',q[-1],'; below 1.5 million:',len(small))
I=random.Random(5).sample(small,60); t0=time.time(); ok=0
for i in I:
    f,t,V,c=T.find(30,A[i]); ok+=t<-1; print('matrix',i,'d',A[i][0],'blocks',len(A[i][1]),'vectors',V,'gap',round(float(f),4),'sum',round(float(t),1),round(time.time()-t0,1),'s')
print('excluded',ok,'of',len(I))
