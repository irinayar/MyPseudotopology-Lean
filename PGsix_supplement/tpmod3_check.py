# PGsix: exact check of the key lemma of Proposition prop:tpmod3.
# For an odd prime p that is not 1 modulo 3 (this includes p = 3), and for q a prime other than 2, 3, p,
# the number 3 * (2^i)^2 + (q^j)^2 is never divisible by p. The exponents only matter modulo p - 1,
# so all pairs (i, j) with 1 <= i, j <= p - 1 are tested for every such prime p < 400.
# Second test: for primes p = 2 mod 3 the congruence b^2 + 3 a^2 = 0 (mod p) has no solution with a != 0.
def primes(n):
    s = [True] * (n + 1)
    s[0] = s[1] = False
    for a in range(2, int(n ** 0.5) + 1):
        if s[a]:
            for b in range(a * a, n + 1, a):
                s[b] = False
    return [a for a in range(2, n + 1) if s[a]]
PR = primes(400)
tested = 0
for p in PR:
    if p == 2 or p % 3 == 1:
        continue
    for q in (5, 7, 11, 13):
        if q == p:
            continue
        for i in range(1, p):
            x = 3 * pow(2, 2 * i, p) % p
            for j in range(1, p):
                assert (x + pow(q, 2 * j, p)) % p != 0, (p, q, i, j)
                tested += 1
print("no odd prime p < 400 with p != 1 (mod 3) divides 3*(2^i)^2 + (q^j)^2  (q = 5, 7, 11, 13)")
print("pairs tested:", tested)
full = 0
for p in PR:
    if p == 2 or p == 3 or p % 3 == 1:
        continue
    for a in range(1, p):
        for b in range(0, p):
            assert (b * b + 3 * a * a) % p != 0, (p, a, b)
            full += 1
print("all residues a != 0, b mod p for primes p = 2 mod 3, p < 400: no solution of b^2 + 3a^2 = 0; cases:", full)
occ = sorted({p for p in PR if p > 3 and any((3 * pow(2, 2 * i, p) + pow(5, 2 * j, p)) % p == 0
                                             for i in range(1, p) for j in range(1, p))})
print("primes < 400 dividing some 3*(2^i)^2 + (5^j)^2:", occ[:12], "...", "all = 1 mod 3:", all(p % 3 == 1 for p in occ))
