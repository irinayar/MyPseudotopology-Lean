# PGseven: exact check of Proposition prop:tpfinite (finitely many exceptional primes).
# For d != 0 let class_d be the set of odd primes p not dividing d for which -d is a square modulo p.
# Let F be a finite set of exceptional primes of class_d (these are the primes of class_d that P omits),
# q an odd prime not dividing d, m = q * prod(F), a = 2^i, b = m^j.
# Claim: every prime factor p of b^2 + d a^2 lies in class_d and not in F (so it lies in P).
#
# Part 1 (modular form of the claim): for every odd prime p < 400 not dividing d, either p is in class_d
#   minus F, or p never divides m^(2j) + d 4^i (all exponent pairs 1 <= i, j <= p - 1 are tested; p | m is
#   included: then the sum is d 4^i mod p, which is not 0).
# Part 2 (direct): the sums themselves are factored (i <= 10, j <= 2) and every prime factor is checked.
def primes(n):
    s = [True] * (n + 1)
    s[0] = s[1] = False
    for a in range(2, int(n ** 0.5) + 1):
        if s[a]:
            for b in range(a * a, n + 1, a):
                s[b] = False
    return [a for a in range(2, n + 1) if s[a]]
PR = primes(400)
BIG = primes(400000)
def is_class(p, d):
    return d % p != 0 and pow((-d) % p, (p - 1) // 2, p) == 1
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
        assert n < 400000 ** 2
        out.add(n)
    return out
examples = [(1, 3, (5, 13)), (3, 5, (7, 13)), (-2, 3, (7, 17)), (2, 5, (3, 11)), (-3, 5, (11,))]
total1 = total2 = 0
for d, q, F in examples:
    for p in F:
        assert is_class(p, d), (d, p)
    m = q
    for p in F:
        m *= p
    cl = {p for p in PR if p > 2 and is_class(p, d)}
    for p in PR:
        if p == 2 or d % p == 0:
            continue
        if p in cl and p not in F:
            continue
        for i in range(1, p):
            a = d * pow(4, i, p) % p
            for j in range(1, p):
                assert (a + pow(m, 2 * j, p)) % p != 0, (d, q, F, p, i, j)
                total1 += 1
    for i in range(1, 11):
        for j in range(1, 3):
            s = m ** (2 * j) + d * 4 ** i
            assert s % 2 == 1 and s != 0
            for p in factor(abs(s)):
                assert d % p != 0 and is_class(p, d) and p not in F and p != q, (d, q, F, i, j, p)
                total2 += 1
    print("d = %d, q = %d, exceptional primes %s, m = %d: ok" % (d, q, list(F), m))
print("part 1: modular pairs tested:", total1)
print("part 2: prime factors of the sums checked (i <= 10, j <= 2):", total2)
