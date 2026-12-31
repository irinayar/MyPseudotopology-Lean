import numpy as np
J=np.load('J6e7.npy').astype(np.float64); B=2*2**.5/3
print("window  a   ratio observed/predicted P(Z>c), a fixed from c=1, c=2,3,4")
for k in (16,18,20,22,24):
    lo,hi=2**k,2**(k+1)
    D=np.arange(lo+1,hi+1,dtype=np.float64); Z=(J[lo+1:hi+1]-np.sqrt(D))/D**(1/6)
    p1=float((Z<=1).mean()); a=((-np.log(1-p1))/B)**(2/3)-1
    out=[]
    for c in (2,3,4):
        out.append(float((Z>c).mean())/np.exp(-B*(c+a)**1.5))
    print(k, round(a,3), [round(x,3) for x in out])
