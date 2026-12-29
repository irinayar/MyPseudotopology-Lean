import numpy as np
def comp2(dd):   # edges source-sink; dd double edges at each source
    E=[]
    for j in range(5):
        if j<dd: E+=[(0,j),(0,j)]
        elif j<2*dd: E+=[(1,j),(1,j)]
        else: E+=[(0,j),(1,j)]
    return E
def K(dd):
    E=[('s',j) for j in range(6)]; F=comp2(dd); k=np.zeros((16,16),int)
    for i in range(6):
        for j in range(6): k[i,j]=1+(i==j)
    for i,(a,b) in enumerate(F):
        for j,(c,d) in enumerate(F): k[6+i,6+j]=(a==c)+(b==d)
    return k
