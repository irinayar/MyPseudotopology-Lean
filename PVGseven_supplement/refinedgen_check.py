"""Numerical verification of Proposition prop:refinedgen (PVGseven.tex):
the refined escape lemma (PVGsix.tex, Section 5, lem:refined) generalizes
from k=l=2 to every k,l>=1. Checks a genuine instance where the coarse
(v,w) condition fails but the refined (v',w') condition succeeds, for
(k,l)=(3,1) (the swapped-family shape).
"""
import math


def ord_mod(a, g):
    o = 1
    x = a % g
    while x != 1:
        x = (x * a) % g
        o += 1
    return o


def v_p(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def lcm(a, b):
    return a * b // math.gcd(a, b)


def check_instance():
    g = 109
    o2 = ord_mod(2, g)
    o3 = ord_mod(3, g)
    vprime = v_p(o2, 3)
    wprime = max(1, v_p(o3, 2))
    L = lcm(lcm(2, o2), o3)
    v = v_p(L, 3)
    w = v_p(L, 2)
    M = 2 ** (w + 2) * 3 ** (v + 1) * g

    a1, a2, a3 = wprime + 2, wprime + 5, wprime + 9
    c1 = vprime + 1
    X = 2 ** a1 + 2 ** a2 + 2 ** a3
    Y = 3 ** c1
    t = X - Y

    assert v_p(Y, 3) >= vprime + 1 and v_p(Y, 3) < v + 1, "refined-only case expected"
    assert v_p(X, 2) >= wprime + 2

    found = None
    for j1 in range(0, 4 * o2, 2):
        n1 = a1 + j1 * o2
        if n1 < w + 2:
            continue
        n2 = a2 + 6 * o2
        n3 = a3 + 6 * o2
        for l1 in range(0, 4 * o3):
            m1 = c1 + l1 * o3
            if m1 < v + 1:
                continue
            lhs = (pow(2, n1, M) + pow(2, n2, M) + pow(2, n3, M) - pow(3, m1, M)) % M
            if lhs == t % M:
                found = (n1, n2, n3, m1)
                break
        if found:
            break
    return g, o2, o3, v, w, vprime, wprime, X, Y, t, found


def check_w_prime_for_known_primes():
    primes = [12451841, 82444289, 3539599361, 5733744641, 331578474497]
    results = []
    for p in primes:
        o3 = ord_mod(3, p)
        wprime = max(1, v_p(o3, 2))
        results.append((p, o3, wprime))
    return results


if __name__ == "__main__":
    g, o2, o3, v, w, vprime, wprime, X, Y, t, found = check_instance()
    print(f"g={g} ord2={o2} ord3={o3} v={v} w={w} v'={vprime} w'={wprime}")
    print(f"X={X} Y={Y} t={t}")
    print("found exponents (n1,n2,n3,m1):", found)
    assert found is not None, "verification failed"

    print()
    print("w' for the five known w>=17 candidate primes:")
    for p, o3, wprime in check_w_prime_for_known_primes():
        print(f"  p={p}  ord_p(3)={o3}  w'={wprime}")
