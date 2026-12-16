# check: for b not = 2 mod 3, n_b = 3b^2-3b+1, n_b+2 = 3(b^2-b+1); all prime
# factors of n_b, and of (n_b+2)/3, are = 1 mod 3 or = 3.
def factors(n):
    f=[]; d=2
    while d*d<=n:
        while n%d==0: f.append(d); n//=d
        d+=1
    if n>1: f.append(n)
    return f

def ok_prime(p):
    return p==3 or p%3==1

bad=[]
checked=0
for b in range(0,3001):
    if b%3==2:
        continue
    n=3*b*b-3*b+1
    m=n+2
    assert m%3==0
    q=m//3
    checked+=1
    if not all(ok_prime(p) for p in factors(n)):
        bad.append(('n',b))
    if not all(ok_prime(p) for p in factors(q)):
        bad.append(('q',b))
    if n%3==0:
        bad.append(('n div3',b))
print('checked',checked,'violations',bad[:10])

# identity check
for b in range(-50,50):
    x1,y1=b-1,b
    x2,y2=b+1,b-2
    Q=lambda x,y: x*x+x*y+y*y
    assert Q(x1,y1)==3*b*b-3*b+1
    assert Q(x2,y2)==3*b*b-3*b+3
print('identity ok')

# residue existence for exceptional primes p (>=7, 1 mod 3)
for p in [7,13,19,31,37,43]:
    free=[b for b in range(p) if (3*b*b-3*b+1)%p and (b*b-b+1)%p]
    print(p, len(free)>0, end='; ')
