# Exact checks of sparse laws on 10 sites (ChatGPT Hourly020209 R07, R08, R09, R13).
from itertools import combinations, permutations
from fractions import Fraction as F
import sympy as sp
lex=[frozenset(c) for c in combinations(range(10),5)]
PAIRS=list(combinations(range(10),2))
def law(d,den):
    W={lex[i]:F(a,den) for i,a in d.items() if a}
    assert all(x>0 for x in W.values()) and sum(W.values())==1
    assert all(sum(x for b,x in W.items() if i in b)==F(1,2) for i in range(10))
    assert all(sum(x for b,x in W.items() if i in b and j in b)==F(2,9) for i,j in PAIRS)
    return W
def rank(S): return sp.Matrix([[1 if (i in b and j in b) else 0 for b in S] for i,j in PAIRS]).rank()
def auts(W):
    n=0; m=0; C={frozenset(set(range(10))-b):x for b,x in W.items()}
    for p in permutations(range(10)):
        img={frozenset(p[i] for i in b):x for b,x in W.items()}
        n+=img==W; m+=img==C
    return n,m
R07={2:3,6:3,45:3,52:3,70:3,76:1,85:2,99:2,103:2,104:2,111:3,147:2,154:2,155:2,168:2,169:2,172:2,173:2,175:1,198:3,200:3,230:3,248:3}
R09={6:3,21:3,52:3,53:3,70:3,76:4,85:2,99:2,103:2,104:2,140:3,149:2,153:2,154:2,167:2,168:2,172:2,200:3,206:3,248:3,249:3}
tab=[(0,4,4),(20,4,4),(36,4,4),(53,4,4),(82,4,3),(84,0,2),(85,4,3),(96,4,3),(98,0,2),(99,4,3),(102,0,2),(104,4,0),(105,0,2),(135,4,4),(147,0,1),(148,4,3),(173,4,3),(174,4,5),(186,4,4),(199,4,4),(214,4,4),(216,4,4),(250,4,4)]
A={i:a for i,a,b in tab}; Bd={i:b for i,a,b in tab}
for name,d,den in (("R07",R07,54),("R09",R09,54),("R08 end A",A,72),("R08 end B",Bd,72)):
    W=law(d,den); r=rank(list(W)); n,m=auts(W)
    print(name,': patterns',len(W),' pair rank',r,' vertex',r==len(W),' symmetries',n,' maps to the complement',m,' labelled copies',3628800//n)
WA=law(A,72); WB=law(Bd,72)
U=set(WA)|set(WB); print('R08 union',len(U),'rank',rank(list(U)),'; the midpoint has',len({b for b in U if WA.get(b,0)+WB.get(b,0)>0}),'patterns')
# end A is a law with 18 equal weights: compare with T21 of PVGten (symmetries 2)
print('end A weights all 1/18:',set(WA.values())=={F(1,18)})
# class of end A by the invariants of PVGten Remark 2.4: (a0..a3), s, symmetries
S=list(WA); a=[0]*4
for T in combinations(range(10),3): a[sum(1 for b in S if set(T)<=b)]+=1
s=len({b^c for b,c in combinations(S,2)})
print('end A: triple histogram',a,' distinct symmetric differences',s,' (class 21 has [2,58,58,2], 132 and 2 symmetries; class 20 has 4)')
