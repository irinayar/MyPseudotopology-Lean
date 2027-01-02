# Conditional entropy of three erased sites for the 21 laws with 18 patterns on 10 sites.
# Bound for every law whose patterns all have five sites on and pair disagreement 5/9:
#   H(X_T | X_rest) <= P(T mixed) log2 3 = (5/6) log2 3, equality iff uniform on all balanced patterns.
# Here: each pattern has probability 1/18; patterns with the same restriction outside T form a group.
import json, itertools, os, math
from collections import Counter
from fractions import Fraction as Fr
L=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'all21.json')))
cls=[20,21,2,3,1,9,13,10,19,8,6,4,5,16,18,11,12,15,14,7,17]   # class numbers of PVGten for all21.json order
bound=5/6*math.log2(3)
for idx,S in enumerate(L):
    hs=Counter(); mixed=Fr(0)
    for T in itertools.combinations(range(10),3):
        tm=sum(1<<i for i in T)
        mixed+=Fr(sum(1 for b in S if 0<bin(b&tm).count('1')<3),18)
        g=Counter(b&~tm for b in S)
        # H = sum over groups (|g|/18) log2 |g|; record the multiset of group sizes
        hs[tuple(sorted((v for v in g.values() if v>1),reverse=True))]+=1
    assert mixed==Fr(5,6)*120
    Hs={k:sum(v/18*math.log2(v) for v in k) for k in hs}
    avg=sum(Hs[k]*m for k,m in hs.items())/120
    p4=sum(1 for x,y in itertools.combinations(S,2) if bin(x&y).count('1')==4)
    assert abs(avg-p4/135)<1e-12 and all(max(k,default=1)<=2 for k in hs)
    print('class',cls[idx],'pairs of blocks meeting in 4 sites',p4,'triples by sizes of groups >1:',dict(sorted(hs.items())),'max H %.4f'%max(Hs.values()),'mean H %.4f'%avg,'bound %.4f'%bound)
