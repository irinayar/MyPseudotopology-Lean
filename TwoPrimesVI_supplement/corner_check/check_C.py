"""Critical constants C_n = ||a theta1 - b theta2|| / F at the left ends of stretches, two bases, rational targets.

Checks the key inequality of the proposition on rational targets at the corner: C_n > k/(D M_t) for every stretch
(M_t = max of f at the two ends), and shows the lower limit L of C_n. Exact integers for a, b, g."""
import math
import sys
from fractions import Fraction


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


def run(p, q, th1, th2, nmax=1500):
    fp, fq = factor(p), factor(q)
    primes = set(fp) & set(fq)
    lam = sum(math.log(l) * min(fp[l] / math.log(p), fq[l] / math.log(q)) for l in primes)
    mu_second = lambda A, B, fa, fb: sum(math.log(l) * fb[l] / math.log(B) for l in primes if fb[l] / math.log(B) < fa[l] / math.log(A))
    f = lambda d, mu: math.exp(mu * d) + math.exp((mu - 1) * d)
    ends = {}
    for name, (A, B, fa, fb) in (("first", (p, q, fp, fq)), ("second", (q, p, fq, fp))):
        mu = mu_second(A, B, fa, fb)
        ends[name] = (mu, max(f(0, mu), f(math.log(B), mu)))
    D = math.lcm(th1.denominator, th2.denominator)
    th = {p: th1, q: th2}
    rows = []
    for name, (A, B, fa, fb) in (("first", (p, q, fp, fq)), ("second", (q, p, fq, fp))):
        for n in range(40, nmax):
            y = n * math.log(A)
            nB = int(y // math.log(B))
            PA, PB = A ** n, B ** nB
            g = math.gcd(PA, PB)
            a_, b_ = PB // g, PA // g  # a = P_second/g, b = P_first/g with (first, second) = (A, B)
            # u = a*theta_(first) - b*theta_(second) in the labelling of the stretch (sign irrelevant)
            u = a_ * th[A] - b_ * th[B]
            dist = abs(u - round(u))
            k = dist * D
            lnF = math.log(PA + PB) - math.log(g) - (1 - lam) * y
            F = math.exp(lnF)
            mu, M = ends[name]
            C_n = float(dist) / F
            bound = float(k) / (D * M) if k > 0 else 0.0
            rows.append((name, n, int(k), C_n, bound))
    bad = [r for r in rows if r[2] > 0 and not r[3] > r[4]]
    pos = [r for r in rows if r[2] > 0]
    L = min(r[3] for r in pos) if pos else None
    zeros = sum(1 for r in rows if r[2] == 0)
    print("bases", p, q, "targets", th1, th2, "lambda %.4f" % lam, "corner R = %.4f" % (2 - lam))
    print("  stretches", len(rows), "with k = 0:", zeros, "| violations of C_n > k/(D M_t):", len(bad))
    if pos:
        r0 = min(pos, key=lambda r: r[3])
        print("  smallest C_n over the stretches with k >= 1: %.5f (type %s, n = %d, k = %d); sup-bound k/(D M) there %.5f" % (r0[3], r0[0], r0[1], r0[2], r0[4]))
        print("  smallest k/(D M_t) over classes: %.5f" % min(r[4] for r in pos))


if __name__ == "__main__":
    for (p, q, t1, t2) in ((6, 12, Fraction(1, 3), Fraction(0)), (6, 12, Fraction(1, 5), Fraction(2, 5)), (2, 3, Fraction(1, 2), Fraction(0)),
                           (2, 3, Fraction(1, 3), Fraction(1, 7)), (6, 10, Fraction(1, 4), Fraction(1, 3)), (10, 12, Fraction(1, 7), Fraction(3, 7))):
        run(p, q, t1, t2)
