# PGseven: exact check of Proposition prop:tpnth (classes of N-th power residues).
# For N >= 1 and coprime integers u != 0, v odd let C(N; u, v) be the set of odd primes p not dividing u v for
# which u t^N = -v is solvable modulo p. Let F be a finite subset of C(N; u, v) (the exceptional primes that P
# omits), q an odd prime not dividing u v and not in F, m = q * prod(F), a = 2^i, b = m^j.
# Claim: every prime factor p of u a^N + v b^N lies in C(N; u, v), is not in F, and is different from q.
#
# Part 1 (modular form): for every odd prime p < 400 with p not dividing u v, either p is in C(N; u, v) and not
#   in F, or p never divides u 2^(iN) + v m^(jN) (all exponent pairs 1 <= i, j <= p - 1 are tested).
# Part 2 (direct): the sums themselves are factored (i <= 8, j <= 2, sums below 4.9e13) and every prime factor
#   is checked.
def sieve(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for a in range(2, int(n ** 0.5) + 1):
        if s[a]:
            s[a * a::a] = bytearray(len(s[a * a::a]))
    return s
SV = sieve(7000000)
PR = [p for p in range(3, 400) if SV[p]]
BIG = [p for p in range(2, 7000000) if SV[p]]
def factor(n):
    out = set()
    for p in BIG:
        if p * p > n:
            break
        if n % p == 0:
            out.add(p)
            while n % p == 0:
                n //= p
    if n > 1:
        assert n < 7000000 ** 2
        out.add(n)
    return out
from math import gcd
def in_class_brute(p, N, u, v):
    if (u * v) % p == 0:
        return False
    return any((u * pow(t, N, p) + v) % p == 0 for t in range(p))
def in_class(p, N, u, v):
    # u t^N = -v is solvable mod p iff c = -v/u is an N-th power, iff c^((p-1)/gcd(N, p-1)) = 1
    if (u * v) % p == 0:
        return False
    c = (-v * pow(u, -1, p)) % p
    return pow(c, (p - 1) // gcd(N, p - 1), p) == 1
examples = [(3, 2, 1), (3, 1, 3), (4, 3, 5), (5, 1, 1), (6, 5, 7), (3, -2, 5)]
total1 = total2 = 0
for N0, u0, v0 in [(3, 2, 1), (3, 1, 3), (4, 3, 5), (5, 1, 1), (6, 5, 7), (3, -2, 5)]:
    for p0 in PR:
        assert in_class(p0, N0, u0, v0) == in_class_brute(p0, N0, u0, v0), (p0, N0, u0, v0)
print('class test (power criterion = brute force) verified for primes p < 400')
for N, u, v in examples:
    assert v % 2 == 1 and u != 0
    cl = [p for p in PR if in_class(p, N, u, v)]
    F = tuple(cl[:2])
    q = next(p for p in PR if (u * v) % p != 0 and p not in F)
    m = q
    for p in F:
        m *= p
    for p in PR:
        if (u * v) % p == 0:
            continue
        if p in cl and p not in F:
            continue
        for i in range(1, p):
            a = u * pow(2, i * N, p) % p
            for j in range(1, p):
                assert (a + v * pow(m, j * N, p)) % p != 0, (N, u, v, F, q, p, i, j)
                total1 += 1
    checked = 0
    for i in range(1, 9):
        for j in range(1, 3):
            s = u * 2 ** (i * N) + v * m ** (j * N)
            assert s % 2 == 1 and s != 0
            if abs(s) >= 49 * 10 ** 12:
                continue
            for p in factor(abs(s)):
                assert p not in F and p != q and in_class(p, N, u, v), (N, u, v, F, q, i, j, p)
                total2 += 1
                checked += 1
    print("N = %d, u = %d, v = %d, exceptional primes %s, q = %d, m = %d: ok (%d prime factors)" % (N, u, v, list(F), q, m, checked))
print("part 1: modular pairs tested:", total1)
print("part 2: prime factors of the sums checked:", total2)
