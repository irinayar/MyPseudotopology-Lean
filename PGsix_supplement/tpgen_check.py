# PGsix: exact check of the key lemma of Proposition prop:tpgen.
# For N = 2^k and an odd prime p not congruent to 1 modulo 2N, and for an odd prime q != p,
# 2^(i*N) + q^(j*N) is never divisible by p. The exponents only matter modulo p - 1, so
# all pairs (i, j) with 1 <= i, j <= p - 1 are tested for every such prime p < 400.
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
for k in (1, 2, 3, 4):
    N = 2 ** k
    for p in PR:
        if p == 2 or p % (2 * N) == 1:
            continue
        for q in (3, 5, 7, 11):
            if q == p:
                continue
            for i in range(1, p):
                a = pow(2, i * N, p)
                for j in range(1, p):
                    assert (a + pow(q, j * N, p)) % p != 0, (k, p, q, i, j)
                    tested += 1
    print("N = %d: no odd prime p < 400 with p != 1 (mod %d) divides 2^(iN) + q^(jN)  (q = 3, 5, 7, 11)" % (N, 2 * N))
print("pairs tested:", tested)
# the primes that do occur, for comparison: all are 1 mod 2N
for k in (1, 2, 3):
    N = 2 ** k
    occ = sorted({p for p in PR if p > 2 for i in range(1, p) for j in range(1, p, 1) if (pow(2, i * N, p) + pow(3, j * N, p)) % p == 0 and p != 3})
    print("N = %d: primes < 400 dividing some 2^(iN) + 3^(jN):" % N, occ[:12], "...", "all = 1 mod %d: %s" % (2 * N, all(p % (2 * N) == 1 for p in occ)))
