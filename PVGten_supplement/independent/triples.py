# Triple multiplicities t (blocks containing a given 3-set) for the 21 laws with 18 patterns on 10 sites.
# Blocks are bitmasks as in all21.json. Checks a0+a3 = sum_{B<C} binom(|B cap C|,3) - 60 and the symmetric-difference count.
import json, itertools, os, sys
from math import comb
bits=lambda m: {i for i in range(10) if m>>i&1}
L=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'all21.json')))
for idx,S in enumerate(L):
    B=[bits(b) for b in S]; assert all(len(b)==5 for b in B)
    a=[0]*4
    for t in itertools.combinations(range(10),3):
        a[sum(1 for b in B if set(t)<=b)]+=1
    mom=sum(comb(len(x&y),3) for x,y in itertools.combinations(B,2))
    assert a[0]+a[3]==mom-60 and sum(a)==120 and a[1]+2*a[2]+3*a[3]==180
    sd=len({frozenset(x^y) for x,y in itertools.combinations(B,2)})
    print(idx, a, 'a0+a3 =',a[0]+a[3], 'symdiff',sd)
