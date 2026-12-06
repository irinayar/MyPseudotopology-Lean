"""Check F = (a+b) e^{-(1-lambda) y} = (1+e^{-delta}) e^{mu delta} at the left ends of stretches, bases 6 and 12."""
import math


def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


p, q = 6, 12
fp, fq = factor(p), factor(q)
lam = sum(math.log(l) * min(fp.get(l, 0) / math.log(p), fq.get(l, 0) / math.log(q)) for l in set(fp) | set(fq))
# mu for a stretch beginning with the first base: primes where the second base has the smaller v/ln
mu_q = sum(math.log(l) * fq[l] / math.log(q) for l in fq if l in fp and fq[l] / math.log(q) < fp[l] / math.log(p))
mu_p = sum(math.log(l) * fp[l] / math.log(p) for l in fp if l in fq and fp[l] / math.log(p) < fq[l] / math.log(q))
print("lambda", round(lam, 5), "mu(first base starts)", round(mu_q, 5), "mu(second base starts)", round(mu_p, 5))
worst = 0.0
for start, (b1, b2, mu) in (("first", (p, q, mu_q)), ("second", (q, p, mu_p))):
    for n in range(60, 400, 7):
        y = n * math.log(b1)
        n2 = int(y // math.log(b2))
        P1, P2 = b1 ** n, b2 ** n2
        g = math.gcd(P1, P2)
        delta = y - n2 * math.log(b2)
        lnF = math.log((P1 + P2) // g + ((P1 + P2) % g) / g) - (1 - lam) * y
        lnf = math.log(1 + math.exp(-delta)) + mu * delta
        worst = max(worst, abs(lnF - lnf))
print("largest |ln F - ln f| over both types:", worst)
