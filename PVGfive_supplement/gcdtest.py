"""Direct test of the full gcd g(a,b) = gcd(2^a-1, 3^b-1) as the modulus M' (every divisor of g is subsumed: if t passes g, it passes every divisor of g).
Full modulus M = 2^(w+2) 3^(v+1) g, w and v from L = lcm(2, ord2, ord3); eventual cycles of 2^n and 3^m mod M;
A = sums of two terms of the cycle of 2 (unordered pairs with repetition), B likewise for 3, as Python sets of residues;
t is excluded iff A and t + B are disjoint.
Arguments: gcd pickle, time cap in seconds, part, nparts.  Output: one line per (a, b, g) with the values excluded."""
import sys, pickle, time
from math import gcd

TS = [-300, -278, -222, -74, 68, 84, 156, 182]
KNOWN = [-220, -214, -166, -142, -98, 30, 52, 60, 90, 252, 276]


def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def prime_factors(n):
    f = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            f.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        f.append(n)
    return f


def order_dividing(base, m, n):
    o = n
    for p in prime_factors(n):
        while o % p == 0 and pow(base, o // p, m) == 1:
            o //= p
    return o


def cycle(p, M):
    x = 1
    seen = {}
    a = []
    while x not in seen:
        seen[x] = len(a)
        a.append(x)
        x = x * p % M
    return a[seen[x]:]


def test(g, a, b, ts):
    o2, o3 = order_dividing(2, g, a), order_dividing(3, g, b)
    L = o2 * o3 // gcd(o2, o3)
    L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    M = 2 ** (w + 2) * 3 ** (v + 1) * g
    ca, cb = cycle(2, M), cycle(3, M)
    A = {(ca[i] + ca[j]) % M for i in range(len(ca)) for j in range(i, len(ca))}
    B = {(cb[i] + cb[j]) % M for i in range(len(cb)) for j in range(i, len(cb))}
    out = [t for t in ts if not any(((x + t) % M) in A for x in B)] if len(B) < 4 else None
    if out is None:
        out = []
        for t in ts:
            hit = False
            for x in B:
                if (x + t) % M in A:
                    hit = True
                    break
            if not hit:
                out.append(t)
    return o2, o3, v, w, len(ca), len(cb), len(A), len(B), out


if __name__ == "__main__":
    gs = pickle.load(open(sys.argv[1], "rb"))
    tmax = float(sys.argv[2])
    part, nparts = int(sys.argv[3]), int(sys.argv[4])
    which = sys.argv[5] if len(sys.argv) > 5 else "eight"
    ts = TS if which == "eight" else TS + KNOWN
    T0 = time.time()
    items = sorted(gs.items(), key=lambda kv: kv[0])
    n = 0
    for i, (g, (a, b)) in enumerate(items):
        if i % nparts != part:
            continue
        if time.time() - T0 > tmax:
            print("TIMEOUT at index", i, "g bits", g.bit_length(), flush=True)
            break
        o2, o3, v, w, na, nb, sa, sb, out = test(g, a, b, ts)
        n += 1
        print(g, "a", a, "b", b, "ord", o2, o3, "v", v, "w", w, "cyc", na, nb, "sums", sa, sb, "excluded", out, flush=True)
    print("done tested", n, "time", round(time.time() - T0), flush=True)
