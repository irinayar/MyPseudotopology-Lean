"""Exact finite computation of empty windows (non-zero digits) for several integer bases.

For each base p let n = floor(Y/ln p) and m = floor(R*Y/ln p).  A number in [0,1) has no non-zero digit at the
places n+1..m of the base p exactly when it lies in some [a/p^n, a/p^n + p^-m).  The program lists all choices of
one such interval for each base which have a common point, and counts those whose left ends a/p^n are all equal
(they lie on the common grid) and those where they are not ('non-trivial').

Exact integer arithmetic; only n and m are obtained from floating logarithms (Y and R are chosen away from the
jump points).  This is a computation at small heights and is no part of a proof.

Usage: python -I empty_windows.py
"""
import itertools
import math


def count(bases, Y, R):
    data = []
    for p in bases:
        n = int(Y / math.log(p))
        m = int(R * Y / math.log(p))
        data.append((p ** n, p ** m))
    d = min(range(len(bases)), key=lambda i: data[i][0])
    A, AM = data[d]
    others = [i for i in range(len(bases)) if i != d]
    trivial = nontrivial = 0
    for a in range(A):
        right = a * (AM // A) + 1                      # right end of the driver interval, times AM
        cands = []
        for j in others:
            B, BM = data[j]
            lo = ((a * BM - A) * B) // (A * BM) + 1    # b/B + 1/BM > a/A
            hi = -((-right * B) // AM) - 1             # b/B < right/AM
            lo, hi = max(lo, 0), min(hi, B - 1)
            if lo > hi:
                break
            cands.append(range(lo, hi + 1))
        else:
            for choice in itertools.product(*cands):
                ends = [(a, A, AM)] + [(b, data[j][0], data[j][1]) for b, j in zip(choice, others)]
                ok = True
                for (x, X, XM), (y, Y_, YM) in itertools.combinations(ends[1:], 2):
                    # [x/X, x/X+1/XM) and [y/Y, y/Y+1/YM) must meet
                    left_x_num, left_y_num = x * Y_, y * X                 # over X*Y_
                    if left_x_num <= left_y_num:
                        ok = (left_y_num - left_x_num) * XM < X * Y_
                    else:
                        ok = (left_x_num - left_y_num) * YM < X * Y_
                    if not ok:
                        break
                if ok:
                    x, X, _ = ends[0]
                    if all(y * X == x * Y_ for y, Y_, _ in ends[1:]):
                        trivial += 1
                    else:
                        nontrivial += 1
    return trivial, nontrivial


def lam(block):
    """lambda(B) = sum over primes r of min over p in B of v_r(p)/ln p, times ln r."""
    def factor(n):
        f, r = {}, 2
        while r * r <= n:
            while n % r == 0:
                f[r] = f.get(r, 0) + 1
                n //= r
            r += 1
        if n > 1:
            f[n] = f.get(n, 0) + 1
        return f
    fs = [(p, factor(p)) for p in block]
    primes = set().union(*[set(f) for _, f in fs])
    return sum(min(f.get(r, 0) / math.log(p) for p, f in fs) * math.log(r) for r in primes)


def partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in partitions(rest):
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]
        yield [[first]] + part


def ratios(bases):
    lc = lam(bases)
    T = max((sum(lam(B) for B in P) - lc) / (len(P) - 1) for P in partitions(list(bases)) if len(P) >= 2)
    return lc, T


def E(bases, R):
    return max(sum(lam(B) for B in P) - (len(P) - 1) * R for P in partitions(list(bases)))


def control_by_digits(bases, Y, R, samples=4000):
    """Compare the interval description with direct digit extraction on rational points."""
    D = 1000003 * 999983
    checked = 0
    for k in range(samples):
        num = (k * 7919 * 104729 + 12345) % D
        for p in bases:
            n = int(Y / math.log(p))
            m = int(R * Y / math.log(p))
            digits_zero = all((num * p ** (i - 1) * p // D) % p == 0 for i in range(n + 1, m + 1))
            a = num * p ** n // D
            in_interval = num * p ** m - a * p ** (m - n) * D < D
            assert digits_zero == in_interval, (p, num)
            checked += 1
    return checked


if __name__ == "__main__":
    print("digit controls:", sum(control_by_digits(b, 6.0, 1.5) for b in ([6, 10], [6, 10, 14])))
    for bases, ratios_list, heights in (
            ([6, 10, 14], (1.15, 1.25, 1.5, 1.7, 1.9), (8.0, 10.0, 12.0, 14.0)),
            ([6, 10], (1.4, 1.6, 1.85, 2.0), (8.0, 10.0, 12.0, 14.0)),
            ([6, 15, 21], (1.2, 1.55, 1.8), (8.0, 10.0, 12.0, 14.0))):
        lc, T = ratios(bases)
        print("bases %s  lambda_c=%.4f  T=%.4f" % (bases, lc, T))
        for R in ratios_list:
            row = []
            for Y in heights:
                t, nt = count(bases, Y, R)
                row.append("Y=%g: grid %d, other %d" % (Y, t, nt))
            print("  R=%.2f (%s T)  E(R)=%.3f | %s" % (R, "above" if R > T else "below", E(bases, R), " | ".join(row)))
