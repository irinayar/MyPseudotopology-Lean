# check: for b not = 2 mod 3, n=2b^2-2b+1 and n+4 have all prime factors = 1 mod 4 (odd numbers)
def factors(n):
    f=[];d=2
    while d*d<=n:
        while n%d==0: f.append(d); n//=d
        d+=1 if d==2 else 2
    if n>1: f.append(n)
    return f
bad=[];cnt=0;excl=[]
for b in range(1,3001):
    n=2*b*b-2*b+1; m=n+4
    ok=all(p%4==1 for p in factors(n)+factors(m))
    if b%3!=2:
        cnt+=1
        if not ok: bad.append(b)
    else:
        if ok: excl.append(b)
print('checked',cnt,'violations',bad[:5],'b=2 mod 3 that still pass',len(excl))
print('identity', all((b-1)**2+b**2==2*b*b-2*b+1 and (b-2)**2+(b+1)**2==2*b*b-2*b+5 for b in range(-50,50)))
# avoidance of a finite set F={5,13,17,29}: exists residue mod p
for p in [5,13,17,29,37,41]:
    ok=[b for b in range(p) if (2*b*b-2*b+1)%p and (2*b*b-2*b+5)%p]
    print(p,len(ok)>0,end='; ')
