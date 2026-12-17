def factors(n):
    f=[]; d=2
    while d*d<=n:
        while n%d==0: f.append(d); n//=d
        d+=1
    if n>1: f.append(n)
    return f

def ok_prime(p):
    return p==7 or p%7 in (1,2,4)

Q=lambda x,y: x*x+x*y+2*y*y
bad=[]
checked=0
for n in range(0,3001):
    if n%7==3:
        continue
    a=4*n*n-3*n+1
    b=a+21
    checked+=1
    import math
    if math.gcd(n-1,n)!=1: bad.append(('gcd1',n))
    if math.gcd(n+4,n-3)!=1: bad.append(('gcd2',n))
    if not all(ok_prime(p) for p in factors(a)): bad.append(('a',n,factors(a)))
    if not all(ok_prime(p) for p in factors(b)): bad.append(('b',n,factors(b)))
print('checked',checked,'violations',bad[:10])

# identity check
for n in range(-50,50):
    assert Q(n-1,n)==4*n*n-3*n+1
    assert Q(n+4,n-3)==4*n*n-3*n+22

print('identity ok')

# residue existence for exceptional primes p in {1,2,4} mod7, p!=7
for p in [2,11,23,29,37,43,53]:
    free=[b for b in range(p) if (4*b*b-3*b+1)%p and (4*b*b-3*b+22)%p]
    print(p, p%7, len(free)>0, end='; ')
