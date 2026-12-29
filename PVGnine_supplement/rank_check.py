"""Exact rank (integers, fraction-free elimination) of C - 24 I for the matrices in open.json; delta = 18 - rank.
Compares with the floating-point value used by heavysets7.py.   Usage: python rank_check.py FOLDER"""
import sys,json,collections
import numpy as np
from sixtriples import matrix
def rank(A):
    A=[[int(x) for x in r] for r in A]; r=0; last=1
    for c in range(len(A[0])):
        p=next((i for i in range(r,len(A)) if A[i][c]),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]
        for i in range(r+1,len(A)): A[i]=[(A[r][c]*A[i][j]-A[i][c]*A[r][j])//last for j in range(len(A[0]))]
        last=A[r][c]; r+=1
    return r
rows=json.load(open(sys.argv[1]+'/structures_18.json')); L=json.load(open('open.json')); n=collections.Counter()
for i in L:
    A=matrix(rows[i])[2]-24*np.eye(18,dtype=int); d=18-rank(A); f=18-int(np.linalg.matrix_rank(A.astype(float),tol=1e-6)); assert d==f,(i,d,f); n[d]+=1
print(len(L),'matrices, exact and floating-point delta agree; delta: number of matrices',sorted(n.items()))
