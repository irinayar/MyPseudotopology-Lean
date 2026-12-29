from fractions import Fraction as F
# ten blocks of one colour: v=3 on one vertex b of the other colour, -+1 on one vertex of each of ten blocks, p of them neighbours of b
def val(n,p):
    e=F(4,n-2);k=6-2*e; one=3-p+(10-p); c=-3+(10-2*p)      # b has colour -1
    return k*19+c*c-(1-e)*one**2+4*2*(-3*p)
for n in range(22,200,4):
    if all(val(n,p)<0 for p in range(11)): print("ten blocks impossible from n =",n); break
assert all(val(n,p)<0 for n in range(90,5000,4) for p in range(11))
print([str(val(90,p)) for p in range(11)])
