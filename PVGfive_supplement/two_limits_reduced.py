"""Two limits on each side, reduced test (Lemma: only the part of M prime to 6 matters).

For M' prime to 6 let L = lcm(ord_{M'}(2), ord_{M'}(3), 2), v = v_3(L), w = v_2(L).
Then t lies in A_M + A_M - B_M - B_M for every M = 2^a 3^b M' (a, b arbitrary) if and only if
there are r1, r2, s1, s2 with
  (a) 2^r1 + 2^r2 - 3^s1 - 3^s2 = t      (mod M'),
  (b) 2^r1 + 2^r2              = t      (mod 3^(v+1)),
  (c) 3^s1 + 3^s2              = -t     (mod 2^(w+2)).
Usage: python -I two_limits_reduced.py T MPMAX     (all |t| <= T, all M' <= MPMAX prime to 6)
       python -I two_limits_reduced.py --one t MPMAX
Prints, for each t excluded, the least M' that excludes it, and the survivors.
"""
import sys
from math import gcd


def order(g, m):
    if m == 1:
        return 1
    x, k = g % m, 1
    while x != 1:
        x = x * g % m
        k += 1
    return k


def lcm(a, b):
    return a * b // gcd(a, b)


def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def sumset_mask(gen, L, N):
    full = (1 << N) - 1
    pts = {pow(gen, r, N) for r in range(L)}
    base = 0
    for x in pts:
        base |= 1 << x
    out = 0
    for x in pts:
        out |= ((base << x) | (base >> (N - x))) & full if x else base
    return out


def classes(mask, N, Mp, q):
    """split the residues mod N = Mp*q (CRT) by their class mod q; return {c: mask over Mp}"""
    res = {}
    m = mask
    i = 0
    while m:
        if m & 1:
            c = i % q
            res[c] = res.get(c, 0) | (1 << (i % Mp))
        m >>= 1
        i += 1
    return res


def data(Mp):
    L = lcm(lcm(order(2, Mp), order(3, Mp)), 2)
    v, w = vp(L, 3), vp(L, 2)
    q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
    P = sumset_mask(2, L, Mp * q3)
    Q = sumset_mask(3, L, Mp * q2)
    return classes(P, Mp * q3, Mp, q3), classes(Q, Mp * q2, Mp, q2), q3, q2


def passes(t, Mp, SF, SG, q3, q2):
    F = SF.get(t % q3, 0)
    G = SG.get((-t) % q2, 0)
    if not F or not G:
        return False
    full = (1 << Mp) - 1
    k = t % Mp
    # need g in G with (t+g) mod Mp in F  <=>  G & rot(F, -t) != 0
    Fs = ((F >> k) | (F << (Mp - k))) & full if k else F
    return (Fs & G) != 0


if __name__ == "__main__":
    if sys.argv[1] == "--one":
        t, MPMAX = int(sys.argv[2]), int(sys.argv[3])
        ts = [t]
    else:
        T, MPMAX = int(sys.argv[1]), int(sys.argv[2])
        ts = list(range(-T, T + 1))
    first = {}
    for Mp in range(1, MPMAX + 1):
        if Mp % 2 == 0 or Mp % 3 == 0:
            continue
        SF, SG, q3, q2 = data(Mp)
        for t in ts:
            if t not in first and not passes(t, Mp, SF, SG, q3, q2):
                first[t] = Mp
    surv = [t for t in ts if t not in first]
    print("M' <=", MPMAX, "survivors:", len(surv), "of", len(ts))
    print(surv if len(surv) <= 400 else surv[:400])
    from collections import Counter
    print("least excluding M':", sorted(Counter(first.values()).items()))
