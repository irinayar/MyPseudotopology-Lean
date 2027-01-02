# Exact check of a law with 23 patterns on 10 sites (ChatGPT Hourly020209 R07).
# A law on 10 sites: probabilities on balanced sign patterns (five plus signs) with
# P(x_i=+)=1/2 and E[x_i x_j]=-1/9, i.e. P(x_i=x_j=+)=2/9 for all i<j.
from itertools import combinations
from fractions import Fraction as F
import sympy as sp
L=[("01236",3),("01245",3),("01489",3),("01678",3),("02389",3),("02468",1),("02579",2),("03479",2),
   ("03569",2),("03578",2),("04567",3),("12469",2),("12578",2),("12579",2),("13478",2),("13479",2),
   ("13568",2),("13569",2),("13579",1),("23458",3),("23467",3),("26789",3),("45689",3)]
B=[frozenset(int(c) for c in s) for s,_ in L]; w=[F(a,54) for _,a in L]
lex=list(combinations(range(10),5)); idx=[lex.index(tuple(sorted(b))) for b in B]
print('lexicographic indices',idx)
assert len(set(B))==23 and all(len(b)==5 for b in B) and all(x>0 for x in w) and sum(w)==1
assert all(sum(x for b,x in zip(B,w) if i in b)==F(1,2) for i in range(10))
assert all(sum(x for b,x in zip(B,w) if i in b and j in b)==F(2,9) for i,j in combinations(range(10),2))
E=[]
for b,x in zip(B,w):
    y=[1 if i in b else -1 for i in range(10)]; E.append(x*sum(y[i]*y[j] for i,j in combinations(range(10),2)))
assert sum(E)==45*F(-1,9)
print('23 patterns, positive weights summing to 1, site and pair conditions hold exactly')
A=sp.Matrix([[1 if (i in b and j in b) else 0 for b in B] for i,j in combinations(range(10),2)])
print('rank of the 45 x 23 pair-incidence matrix:',A.rank())
# vertex: no other law has support inside these 23 patterns (columns independent)
rows=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,17,18,19,20,21,22,30,33]
print('determinant of the stated 23 rows:',A.extract(rows,list(range(23))).det())
# any law with support exactly these 23: since columns independent, the weights are unique
sol=A.solve_least_squares(sp.Matrix([F(2,9)]*45)) if False else None
# orbit size: symmetries of the support with weights (permutations of sites)
import itertools
W={b:x for b,x in zip(B,w)}
aut=0
for p in itertools.permutations(range(10)):
    ok=True
    for b,x in W.items():
        c=frozenset(p[i] for i in b)
        if W.get(c)!=x: ok=False;break
    aut+=ok
print('site permutations preserving the law:',aut,' labelled copies:',3628800//aut)
comp=frozenset(frozenset(set(range(10))-b) for b in B)
print('complement support has',len(comp),'patterns')
