import numpy as np,itertools,json,sys
n=10; Pt=list(itertools.combinations(range(n),5)); Y=np.array([[int(i in y) for i in range(n)] for y in Pt])
A=np.array([Y[:,i]*Y[:,j] for i,j in itertools.combinations(range(n),2)]).astype(float)
def key(I):
    S=Y[I]; return (len(I),str(sorted(map(tuple,np.sort((S@S.T),axis=1)))))
k1={key(T) for T in json.load(open('vert_1.json'))}
for T in json.load(open('vert_2.json')):
    T=np.array(T); out=np.setdiff1d(np.arange(252),T); U,s,Vt=np.linalg.svd(A[:,T]); Q=U[:,len(T):]; u=Q.T@A[:,out]; nr=np.linalg.norm(u,axis=0)
    print(len(T),'new' if key(T) not in k1 else 'seen','zero images',int((nr<1e-9).sum()),'min norm %.3f'%nr.min(),'sizes of complement classes?',sorted(set((Y[T]@Y[T].T).ravel())))
