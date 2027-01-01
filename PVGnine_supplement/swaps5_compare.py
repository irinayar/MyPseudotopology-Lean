# Test of swaps5_signs.py for three and four pairs.    python swaps5_compare.py 3      python swaps5_compare.py 4
# It applies the inequalities of swaps4_lists.py to every list of types in swaps5_lists_c.json.  The lists that are left must be those of swaps4_lists_c.json.
import sys,json
c=int(sys.argv[1]); sys.argv=['x',str(c),'1']
import swaps4_lists as A, swaps5_signs as B
num=lambda s:tuple({'0':0,'+':1,'-':-1}[x] for x in s)
L=json.load(open(f'swaps5_lists_{c}.json')); K=json.load(open(f'swaps4_lists_{c}.json')); ix={t:i for i,t in enumerate(A.T)}; R=set()
for O in L:
    v=[0]*len(A.T)
    for s in O: v[ix[B.pos(num(s))]]+=1
    if A.ok(v): R.add(B.canon([B.ix[B.pos(num(s))] for s in O]))
Q={B.canon([B.ix[B.pos(num(s))] for s in O]) for O in K}
print('pairs',c,'lists of types',len(L),'left',len(R),'lists of swaps4_lists.py',len(Q),'the same lists',R==Q)
