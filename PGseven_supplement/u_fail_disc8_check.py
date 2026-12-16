# Discriminant -8: Q(x,y)=x^2+2y^2. Primes represented primitively: p=2 (ramified)
# or p = 1,3 mod 8. Check: for n even, n_b=3n^2-2n+1, n_b+10=3n^2-2n+11,
# both odd, and all odd prime factors are = 1 or 3 mod 8.
def factors(n):
    f=[]; d=2
    while d*d<=n:
        while n%d==0: f.append(d); n//=d
        d+=1
    if n>1: f.append(n)
    return f

def ok_prime(p):
    return p!=2 and p%8 in (1,3)

bad=[]
checked=0
for n in range(0,3001,2):   # n even
    a=3*n*n-2*n+1
    c=a+10
    checked+=1
    if a%2==0 or c%2==0:
        bad.append(('parity',n))
    if not all(ok_prime(p) for p in factors(a)):
        bad.append(('a',n,factors(a)))
    if not all(ok_prime(p) for p in factors(c)):
        bad.append(('c',n,factors(c)))
print('checked',checked,'violations',bad[:10])

# identity check
Q=lambda x,y: x*x+2*y*y
for n in range(-50,50):
    assert Q(n-1,n)==3*n*n-2*n+1
    assert Q(n-3,n+1)==3*n*n-2*n+11
print('identity ok')

# gcd check for n even: gcd(n-3,n+1) should be 1
import math
bad2=[n for n in range(0,3001,2) if math.gcd(n-3,n+1)!=1]
print('gcd violations (n even)', bad2[:5])

# residue existence: for p=3, safe class is n=0 mod3 among n even (just check 0 mod3 avoids both)
p=3
print('p=3 check: a%3, c%3 at n=0:', (3*0-0+1)%3, (3*0-0+11)%3)

# for p>3, p=1 or 3 mod8, find a safe residue mod p
for p in [11,17,19,41,43,59,67,73,89,97]:
    free=[b for b in range(p) if (3*b*b-2*b+1)%p and (3*b*b-2*b+11)%p]
    print(p, len(free)>0, end='; ')
