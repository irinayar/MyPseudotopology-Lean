"""Divisors M' > 120000 of gcd(2^a-1, 3^b-1), a,b <= 1000, with expected coincidences lambda(M') < LAMMAX; writes the list."""
import sys, pickle, math, random, time
from math import gcd
LAMMAX = float(sys.argv[1]); T0 = time.time()
g = pickle.load(open("gcd1000.pkl", "rb"))
def isprime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True
def rho(n):
    if n % 2 == 0: return 2
    while True:
        c = random.randrange(1, n); x = y = random.randrange(0, n); d = 1
        while d == 1:
            x = (x * x + c) % n; y = (y * y + c) % n; y = (y * y + c) % n
            d = gcd(abs(x - y), n)
        if d != n: return d
def factor(n, f):
    for p in range(2, 2000):
        while n % p == 0: f[p] = f.get(p, 0) + 1; n //= p
    st = [n] if n > 1 else []
    while st:
        m = st.pop()
        if m == 1: continue
        if isprime(m): f[m] = f.get(m, 0) + 1; continue
        d = rho(m); st += [d, m // d]
def order_dividing(base, m, n_mult, fn):
    """order of base mod m, knowing it divides n_mult whose prime factorisation is fn (dict)."""
    o = n_mult
    for p in fn:
        while o % p == 0 and pow(base, o // p, m) == 1: o //= p
    return o
fcache = {}
def ffull(n):
    if n not in fcache:
        f = {}; factor(n, f); fcache[n] = f
    return fcache[n]
def vp(n, p):
    k = 0
    while n % p == 0: n //= p; k += 1
    return k
out = {}
for x, (a, b) in g.items():
    f = ffull(x)
    divs = [1]
    for p, e in f.items():
        divs = [d * p ** k for d in divs for k in range(e + 1)]
        if len(divs) > 200000: break
    for d in divs:
        if d <= 120000 or d in out: continue
        fa = ffull(a); fb = ffull(b)
        o2 = order_dividing(2, d, a, fa); o3 = order_dividing(3, d, b, fb)
        L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
        v, w = vp(L, 3), vp(L, 2)
        lam = o2 * o2 / (2 * 3 ** (v + 1)) * o3 * o3 / (2 * 2 ** (w + 2)) / d
        if lam < LAMMAX: out[d] = (lam, o2, o3, v, w)
print("gcds", len(g), "candidates lambda <", LAMMAX, ":", len(out), "time", round(time.time() - T0))
pickle.dump(out, open("cand1000.pkl", "wb"))
for d, (lam, o2, o3, v, w) in sorted(out.items(), key=lambda kv: kv[1][0])[:15]: print(d, "lam %.3g" % lam, o2, o3, v, w)
