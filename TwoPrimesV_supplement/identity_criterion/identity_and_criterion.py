"""Two finite checks for Subsection 6.12 of TwoPrimesV.

1. E(1+rho) = 1 - sum_k min(rho, tau_k), with E the maximum over partitions and tau_k the slopes of the
   lower convex hull of the points (s - |Q|, sum over the blocks of 1 - lambda(B)).  Floating point.
2. The least eps for which some t has ||P_i t - theta_i|| <= eps for all i, against
   max_k ||r_k . theta|| / |r_k| for a short basis r_k of the integer vectors with sum r_i P_i = 0
   (three bases).  P_i = p_i^n_i with the n_i taken from floating-point logarithms.

These are finite tests and no part of a proof.
Usage: python -I identity_and_criterion.py
"""
import math
import random
from itertools import product


def factor(n):
    out, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def lam(block):
    fs = [factor(p) for p in block]
    primes = set().union(*[set(f) for f in fs])
    return sum(min(f.get(r, 0) * math.log(r) / math.log(p) for f, p in zip(fs, block)) for r in primes)


def partitions(items):
    if not items:
        yield []
        return
    head, rest = items[0], items[1:]
    for part in partitions(rest):
        yield [[head]] + part
        for i in range(len(part)):
            yield part[:i] + [[head] + part[i]] + part[i + 1:]


def slopes(bases):
    s = len(bases)
    pts = {}
    parts = list(partitions(list(bases)))
    data = []
    for q in parts:
        ls = [lam(b) for b in q]
        v = sum(1 - x for x in ls)
        j = s - len(q)
        data.append((len(q), sum(ls)))
        pts[j] = min(v, pts.get(j, v))
    hull = []
    for x in sorted(pts):
        y = pts[x]
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (y2 - y1) * (x - x1) >= (y - y1) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append((x, y))
    tau = []
    for (x1, y1), (x2, y2) in zip(hull, hull[1:]):
        tau += [(y2 - y1) / (x2 - x1)] * (x2 - x1)
    return tau, data


def check_identity(trials, seed):
    rng = random.Random(seed)
    pool = [n for n in range(2, 400) if set(factor(n)) <= {2, 3, 5, 7, 11}]
    worst, count = 0.0, 0
    for _ in range(trials):
        s = rng.randint(2, 6)
        bases = rng.sample(pool, s)
        tau, data = slopes(bases)
        assert len(tau) == s - 1
        for rho in [0.0, 1.5] + tau + [rng.random() for _ in range(5)]:
            big_e = max(total - (m - 1) * (1 + rho) for m, total in data)
            worst = max(worst, abs(big_e - (1 - sum(min(rho, t) for t in tau))))
            count += 1
    print("identity: %d sets of bases, %d values, largest difference %.2e" % (trials, count, worst))


def dist(x):
    return abs(x - round(x))


def egcd(a, b):
    if b == 0:
        return a, 1, 0
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def short_basis(P):
    """Reduced basis of the integer vectors r with r.P = 0 (three entries)."""
    g = math.gcd(math.gcd(P[0], P[1]), P[2])
    A, B, C = (p // g for p in P)
    h, x, y = egcd(A, B)
    u = [B // h, -A // h, 0]
    v = [-C * x, -C * y, h]
    dot = lambda a, b: sum(i * j for i, j in zip(a, b))
    while True:
        if dot(v, v) < dot(u, u):
            u, v = v, u
        k = (2 * dot(u, v) + dot(u, u)) // (2 * dot(u, u))
        if k == 0:
            break
        v = [b - k * a for a, b in zip(u, v)]
    for r in (u, v):
        assert dot(r, [A, B, C]) == 0
    return u, v


def solvable(P, theta, eps):
    order = sorted(range(3), key=lambda i: -P[i])
    big, mid, small = order
    for m in range(-1, P[big] + 1):
        pieces = [((m + theta[big] - eps) / P[big], (m + theta[big] + eps) / P[big])]
        for i in (mid, small):
            new = []
            for lo, hi in pieces:
                a = math.ceil(P[i] * lo - theta[i] - eps)
                b = math.floor(P[i] * hi - theta[i] + eps)
                for n in range(a, b + 1):
                    l2 = max(lo, (n + theta[i] - eps) / P[i])
                    h2 = min(hi, (n + theta[i] + eps) / P[i])
                    if l2 <= h2:
                        new.append((l2, h2))
            pieces = new
            if not pieces:
                break
        if pieces:
            return True
    return False


def least_eps(P, theta):
    lo, hi = 0.0, 0.5
    for _ in range(22):
        mid = (lo + hi) / 2
        if solvable(P, theta, mid):
            hi = mid
        else:
            lo = mid
    return hi


def check_criterion(bases, heights, targets, seed):
    rng = random.Random(seed)
    for Y in heights:
        P = [p ** int(Y / math.log(p)) for p in bases]
        basis = short_basis(P)
        sizes = [max(abs(c) for c in r) for r in basis]
        ratios = []
        for _ in range(targets):
            theta = [rng.random() for _ in range(3)]
            low = max(dist(sum(c * t for c, t in zip(r, theta))) / n for r, n in zip(basis, sizes))
            ratios.append(least_eps(P, theta) / low)
        print("bases %s Y=%s sizes %s: eps/criterion from %.3f to %.3f over %d targets"
              % (bases, Y, sizes, min(ratios), max(ratios), targets))


check_identity(2000, 1)
for b in ((6, 10, 15), (2, 3, 5), (6, 10, 21)):
    check_criterion(b, (7, 9, 11), 15, 2)
