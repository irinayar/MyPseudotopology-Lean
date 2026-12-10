"""Bounded search: primes p = 1 mod 1024 up to LIM whose modulus has w=v2(lcm(2,ord2,ord3))>=10; direct (2,2) test of the twelve values 
(eleven excluded ones are skipped; eight survivors) with the class-restricted test. Prints one line per prime."""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from math import gcd
from test22_fast import excluded22
from two_limits_fast import order, vp
LIM = int(sys.argv[1]); T0 = time.time(); TMAX = float(sys.argv[2])
TS = [-300, -278, -222, -74, 68, 84, 156, 182]
def isprime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d = n-1; s = 0
    while d % 2 == 0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True
tested = 0
for j in range(1, LIM//1024 + 1):
    p = 1024*j + 1
    if p % 2 == 0 or not isprime(p) or p % 3 == 0: continue
    o2, o3 = order(2, p), order(3, p)
    L = o2*o3//gcd(o2,o3); L = L*2//gcd(L,2)
    v, w = vp(L,3), vp(L,2)
    if w < 10: continue
    if time.time() - T0 > TMAX: print("TIMEOUT at p", p); break
    ex = excluded22(p, TS)
    tested += 1
    print(p, "ord2", o2, "ord3", o3, "v", v, "w", w, "excluded", ex, flush=True)
print("done tested", tested, "time", round(time.time()-T0))
