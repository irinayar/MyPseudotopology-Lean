"""Class-restricted direct test of a full gcd g(a,b) = gcd(2^a-1, 3^b-1) for two limits on each side.
M = 2^(w+2) 3^(v+1) g; eventual cycles of 2^n and 3^m modulo M; for each value t only the pairs of cycle terms of 2 whose sum is = t mod 3^(v+1)
and the pairs of cycle terms of 3 whose sum is = -t mod 2^(w+2) are formed (the other pairs cannot satisfy the congruence mod 3^(v+1), resp. 2^(w+2)),
as Python sets of residues modulo M; t is excluded iff A_t and t + B_t are disjoint.
Usage: gcdclass.py check          -- compares with the unrestricted test on known cases
       gcdclass.py run a b t...   -- test g(a,b) on the values t."""
import sys, time
from math import gcd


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


def setup(a, b):
    g = gcd((1 << a) - 1, 3 ** b - 1)
    o2, o3 = order_dividing(2, g, a), order_dividing(3, g, b)
    L = o2 * o3 // gcd(o2, o3)
    L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    M = 2 ** (w + 2) * 3 ** (v + 1) * g
    return g, o2, o3, v, w, M


def pair_sums_in_class(cyc, q, target, M):
    """all sums (x_i + x_j) mod M, i <= j, with x_i + x_j = target mod q"""
    by = {}
    for i, x in enumerate(cyc):
        by.setdefault(x % q, []).append(i)
    out = set()
    for c, idx in by.items():
        pc = (target - c) % q
        if pc < c or pc not in by:
            continue
        jdx = by[pc]
        if pc == c:
            for ii in range(len(idx)):
                xi = cyc[idx[ii]]
                for jj in range(ii, len(idx)):
                    out.add((xi + cyc[idx[jj]]) % M)
        else:
            for i in idx:
                xi = cyc[i]
                for j in jdx:
                    out.add((xi + cyc[j]) % M)
    return out


def test(a, b, ts):
    g, o2, o3, v, w, M = setup(a, b)
    q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
    ca, cb = cycle(2, M), cycle(3, M)
    res = {}
    sizes = {}
    for t in ts:
        A = pair_sums_in_class(ca, q3, t % q3, M)
        B = pair_sums_in_class(cb, q2, (-t) % q2, M)
        hit = any(((y + t) % M) in A for y in B)
        res[t] = not hit
        sizes[t] = (len(A), len(B))
    return g, o2, o3, v, w, M, len(ca), len(cb), res, sizes


if __name__ == "__main__":
    if sys.argv[1] == "check":
        cases = [(224, 448, [84, 85 - 1, 86]), (320, 640, [182, 156]), (464, 2048, [-278, 68, 156]), (486, 486, [-166, 52, 90, 84]), (270, 60, [-142, 276, 30])]
        for a, b, ts in cases:
            T0 = time.time()
            g, o2, o3, v, w, M, na, nb, res, sizes = test(a, b, ts)
            print(a, b, "g", g, "v,w", v, w, "cyc", na, nb, "excluded", [t for t in ts if res[t]], "passes", [t for t in ts if not res[t]], "sizes", sizes, round(time.time() - T0, 1), "s", flush=True)
    else:
        a, b = int(sys.argv[2]), int(sys.argv[3])
        ts = [int(x) for x in sys.argv[4:]]
        T0 = time.time()
        g, o2, o3, v, w, M, na, nb, res, sizes = test(a, b, ts)
        print(a, b, "g", g, "ord", o2, o3, "v,w", v, w, "cyc", na, nb, "excluded", [t for t in ts if res[t]], "sizes", sizes, round(time.time() - T0, 1), "s", flush=True)
