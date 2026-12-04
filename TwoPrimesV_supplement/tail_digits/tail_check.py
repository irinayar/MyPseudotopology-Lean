"""Finite test of the argument 'a common-grid number has many marks near its end'.

(1) Chain lemma: B = sum of d_t p^(k_t), 0 = k_1 < k_2 < ..., 0 < |d_t| < p, r a prime dividing p,
v = v_r(B).  Claim: while (k_t + 1) log p < v log r, there is a next term and k_(t+1) <= tau (k_t + 1),
tau = log p / (v_r(p) log r).  Tested on random signed expansions forced to be divisible by high powers of r,
and on powers of the other prime factors.
(2) For bases 6, 10 and common-grid numbers T = a/2^h: the number of non-zero digits of T in base 6 plus
base 10, and where they are.
Usage: python -I tail_check.py
"""
import math
import random


def vr(n, r):
    n = abs(n)
    c = 0
    while n % r == 0:
        n //= r
        c += 1
    return c


def signed_terms(B, p):
    """The usual base-p expansion with digits made signed: digits in (-p/2, p/2]."""
    terms, k = [], 0
    while B:
        d = B % p
        if d > p // 2:
            d -= p
        if d:
            terms.append((k, d))
        B = (B - d) // p
        k += 1
    return terms


def usual_terms(B, p):
    terms, k = [], 0
    while B:
        d = B % p
        if d:
            terms.append((k, d))
        B //= p
        k += 1
    return terms


def check_chain(B, p, r, terms):
    assert B != 0 and terms[0][0] == 0
    v = vr(B, r)
    tau = math.log(p) / (vr(p, r) * math.log(r))
    steps = 0
    for t, (k, _) in enumerate(terms):
        if (k + 1) * math.log(p) < v * math.log(r) - 1e-9:
            assert t + 1 < len(terms), ("no next term", B, p, r)
            assert terms[t + 1][0] <= tau * (k + 1) + 1e-9, ("gap", B, p, r, t)
            steps += 1
    return steps


random.seed(7)
tested = steps = 0
for p, r in [(6, 2), (6, 3), (10, 2), (10, 5), (12, 2), (12, 3), (14, 7), (15, 3)]:
    other = p // r ** vr(p, r)
    for e in range(5, 200, 7):
        for B in (other ** e, r ** (3 * e) * (2 * random.randrange(1, 10 ** 6) + 1),
                  -(r ** (2 * e)) * random.randrange(1, 10 ** 9)):
            if B % p == 0:
                continue
            for value, terms in ((B, signed_terms(B, p)), (abs(B), usual_terms(abs(B), p))):
                assert sum(d * p ** k for k, d in terms) == value
                steps += check_chain(value, p, r, terms)
                tested += 1
print("chain lemma: %d expansions, %d steps, no violation" % (tested, steps))

print("common-grid numbers for the bases 6, 10: T = a / 2^h, non-zero digits in base 6 + base 10")
for h in (50, 100, 200, 400, 800, 1600):
    worst = None
    for a in [1, 3, 5, 7, 2 ** (h // 3) + 1] + [2 * random.randrange(0, 2 ** (h - 1)) + 1 for _ in range(40)]:
        total = 0
        for p in (6, 10):
            B = a * (p // 2) ** h          # p^h * T
            total += len(usual_terms(B, p))
        worst = total if worst is None else min(worst, total)
    print("  h=%d  smallest count seen %d  log2(h)=%.1f" % (h, worst, math.log2(h)))
