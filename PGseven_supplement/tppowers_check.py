# PGseven: exact check of Proposition prop:tppowers (powers of two, finitely many exceptional primes).
# Let N = 2^k, F a finite set of primes p = 1 (mod 2N) (the exceptional primes that P omits), q an odd prime
# not in F, m = q * prod(F), a = 2^i, b = m^j.
# Claim: every prime factor p of a^N + b^N is = 1 (mod 2N) and not in F (so it lies in P).
#
# Part 1 (modular form of the claim): for every odd prime p < 400 that is not = 1 (mod 2N), or that is in F,
#   p never divides 2^(iN) + m^(jN) (all exponent pairs 1 <= i, j <= p - 1 are tested).
# Part 2 (direct): the sums themselves are factored (i <= 8, j <= 2, sums below 4.9e13) and every prime
#   factor is checked.
def sieve(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for a in range(2, int(n ** 0.5) + 1):
        if s[a]:
            s[a * a::a] = bytearray(len(s[a * a::a]))
    return s
SV = sieve(7000000)
PR = [p for p in range(2, 400) if SV[p]]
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
examples = [(1, (5,), 3), (2, (17,), 3), (2, (17,), 5), (3, (17, 97), 3)]
total1 = total2 = 0
for k, F, q in examples:
    N = 2 ** k
    for p in F:
        assert p % (2 * N) == 1 and SV[p]
    m = q
    for p in F:
        m *= p
    for p in PR:
        if p == 2:
            continue
        if p % (2 * N) == 1 and p not in F:
            continue
        for i in range(1, p):
            a = pow(2, i * N, p)
            for j in range(1, p):
                assert (a + pow(m, j * N, p)) % p != 0, (k, F, q, p, i, j)
                total1 += 1
    jmax = 2
    for i in range(1, 9):
        for j in range(1, jmax + 1):
            s = 2 ** (i * N) + m ** (j * N)
            assert s % 2 == 1
            if s >= 49 * 10 ** 12:
                continue
            for p in factor(s):
                assert p % (2 * N) == 1 and p not in F and m % p != 0, (k, F, q, i, j, p)
                total2 += 1
    print("k = %d (N = %d), exceptional primes %s, q = %d, m = %d: ok" % (k, N, list(F), q, m))
print("part 1: modular pairs tested:", total1)
print("part 2: prime factors of the sums checked:", total2)
