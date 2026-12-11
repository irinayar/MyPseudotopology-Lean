"""(k,l) = (1,3): one limit of 2^n and three of 3^m.  Direct class-restricted test of a gcd g: t excluded iff there are no n, m1, m2, m3 >= 64 with 2^n - 3^m1 - 3^m2 - 3^m3 = t (mod M),
M = 2^(w+2) 3^(v+1) g.  Modulo 3^(v+1): 2^n = t; modulo 2^(w+2): 3^m1 + 3^m2 + 3^m3 = -t.  Equality x = t + y1 + y2 + y3 is tested modulo g.
Usage: test13.py g o2 o3 t...     (o2 = ord_g 2, o3 = ord_g 3)"""
import sys, time
from math import gcd


def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def run(g, o2, o3, ts):
    L = o2 * o3 // gcd(o2, o3)
    L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
    P2 = o2 * (2 * 3 ** v) // gcd(o2, 2 * 3 ** v)
    P3 = o3 * 2 ** w // gcd(o3, 2 ** w)
    print("g", g, "v,w", v, w, "P2", P2, "P3", P3, flush=True)
    x = pow(2, 64, g); c = pow(2, 64, q3)
    X = []
    for _ in range(P2):
        X.append((x, c))
        x = x * 2 % g; c = c * 2 % q3
    y = pow(3, 64, g); d = pow(3, 64, q2)
    Y = []
    for _ in range(P3):
        Y.append((y, d))
        y = y * 3 % g; d = d * 3 % q2
    # pair sums of the 3-cycle by class modulo q2 (unordered pairs with repetition)
    bycls = {}
    for i, (yv, dv) in enumerate(Y):
        bycls.setdefault(dv, []).append(yv)
    pairs = {}
    keys = list(bycls)
    for d1 in keys:
        for d2 in keys:
            if d2 < d1:
                continue
            s = (d1 + d2) % q2
            S = pairs.setdefault(s, set())
            l1, l2 = bycls[d1], bycls[d2]
            for a in l1:
                for b in l2:
                    S.add((a + b) % g)
    res = {}
    for t in ts:
        T0 = time.time()
        A = [xv for (xv, cv) in X if cv == t % q3]
        hit = False
        for (yv, dv) in Y:
            need = (-t - dv) % q2
            S = pairs.get(need)
            if not S:
                continue
            for xv in set(A):
                if (xv - t - yv) % g in S:
                    hit = True
                    break
            if hit:
                break
        res[t] = not hit
        print("  t", t, "|A|", len(A), "->", "EXCLUDED" if not hit else "passes", round(time.time() - T0), "s", flush=True)
    return res


if __name__ == "__main__":
    g, o2, o3 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    run(g, o2, o3, [int(z) for z in sys.argv[4:]])
