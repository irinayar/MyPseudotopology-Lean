"""Two conditions on the matrix C of a law with exactly 29 classes, tested on the list of 5298 matrices. Integers only.
For C[i][j]=-5 let K consist of i, j and the sites k with C[i][k]+C[j][k]=0. By the structure of these laws
(1) K has six sites, and the columns of C with index in K have the sum 24 on K and -12 elsewhere;
(2) two different sets K, K' have 0, 2 or 3 common sites, and if they have a set A of three common sites, then the entries C[a][b] with a, b in A have the sum 85.
usage: python overlap.py matrices29_d6.json"""
import json,sys
from collections import Counter
from itertools import combinations
from check29 import expand
def fault(C):
    R=range(18); sets=set()
    for i,j in combinations(R,2):
        if C[i][j]==-5:
            K=frozenset([i,j]+[k for k in R if k not in (i,j) and C[i][k]+C[j][k]==0])
            if len(K)!=6: return 'size of K'
            sets.add(K)
    if not sets: return 'no entry -5'
    if any(sum(C[r][k] for k in K)!=(24 if r in K else -12) for K in sets for r in R): return 'column sums'
    for K,L in combinations(sets,2):
        A=K&L
        if len(A) in (1,4,5): return 'number of common sites'
        if len(A)==3 and sum(C[a][b] for a in A for b in A)!=85: return 'three common sites, sum %d'%sum(C[a][b] for a in A for b in A)
    return 'satisfies both, %d sets K'%len(sets)
if __name__=='__main__':
    M=[expand(o) for o in json.load(open(sys.argv[1]))['structures']]
    assert all(len(C)==18 and all(C[i][i]==29 and sum(C[i])==0 for i in range(18)) for C in M)
    r=[fault(C) for C in M]
    print(len(M),'matrices'); [print(n,k) for k,n in Counter(r).most_common()]
