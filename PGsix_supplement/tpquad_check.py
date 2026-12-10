# PGsix: exact check of Proposition prop:tpquad.
# Part 1: for 0 < |d| <= 12 and every odd prime p < 400 with p not dividing d, the congruence
#   b^2 + d a^2 = 0 (mod p) with a != 0 (mod p) has a solution if and only if -d is a square mod p.
# Part 2: for the witnesses x = d * 4^i and y = q^(2j) (q the least odd prime not dividing d, 1 <= i, j <= 8)
#   the sum x + y is odd and every prime factor p of it either divides d (never happens here) or satisfies
#   that -d is a square mod p.
def primes(n):
    s = [True] * (n + 1)
    s[0] = s[1] = False
    for a in range(2, int(n ** 0.5) + 1):
        if s[a]:
            for b in range(a * a, n + 1, a):
                s[b] = False
    return [a for a in range(2, n + 1) if s[a]]
PR = primes(400)
cases = 0
for d in list(range(-12, 0)) + list(range(1, 13)):
    for p in PR:
        if p == 2 or d % p == 0:
            continue
        squares = {x * x % p for x in range(p)}
        solv = any((b * b + d * a * a) % p == 0 for a in range(1, p) for b in range(p))
        assert solv == ((-d) % p in squares), (d, p)
        cases += 1
print("part 1: equivalence verified for 24 values of d and all odd primes p < 400 not dividing d; cases:", cases)
BIG = primes(500000)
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
        out.add(n)
    return out
tested = 0
worst = 0
for d in list(range(-12, 0)) + list(range(1, 13)):
    q = next(r for r in (3, 5, 7) if d % r != 0)
    for i in range(1, 9):
        for j in range(1, 9):
            s = d * 4 ** i + q ** (2 * j)
            assert s % 2 == 1 and s != 0
            for p in factor(abs(s)):
                assert d % p != 0, (d, i, j, p)
                assert (-d) % p in {x * x % p for x in range(p)} if p < 3000 else pow(-d % p, (p - 1) // 2, p) == 1, (d, i, j, p)
                worst = max(worst, p)
            tested += 1
print("part 2: sums d*4^i + q^(2j), i, j <= 8, d in [-12, 12] \\ {0}: all prime factors have -d a square; sums tested:", tested)
print("largest prime factor met:", worst)
