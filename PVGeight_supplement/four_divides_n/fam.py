# the block matrices with a family of solutions of 2m+2=C m', 2m'+2=C^T m: all positive integer solutions with at most 44 sites
from itertools import product
FAM=[((-1,1,1,1),(1,-1,1,1),(1,1,1,1)),((-1,1,1,1),(1,-1,1,1),(1,1,-1,1),(1,1,1,1)),((-1,1,1,1,1),(1,-1,1,1,1),(1,1,-1,1,1)),((-1,1,1,1,1),(1,-1,1,1,1),(1,1,-1,1,1),(1,1,1,-1,1)),((-1,1,1,1,1),(1,-1,1,1,1),(1,1,-1,1,1),(1,1,1,-1,1),(1,1,1,1,-1))]
for C in FAM:
    a,b=len(C),len(C[0]); S=set(); c=0
    for m in product(range(1,13),repeat=a):
        w=[sum(C[i][j]*m[i] for i in range(a))-2 for j in range(b)]
        if any(x<=0 or x%2 for x in w): continue
        w=[x//2 for x in w]
        if all(sum(C[i][j]*w[j] for j in range(b))==2*m[i]+2 for i in range(a)): S.add(sum(m)+sum(w)); c+=1
    print(a,b,"solutions",c,"numbers of sites",sorted(S))
