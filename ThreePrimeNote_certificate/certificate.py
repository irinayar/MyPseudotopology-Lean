from bisect import bisect_left, bisect_right
from fractions import Fraction


def ceil_div(x, q):
    return -((-x) // q)


def residues(p, depth, a, b):
    period, allowed = 1, [0]
    for j in range(1, depth + 1):
        q = p ** (j * j)
        w = (a * q - 1) // b
        lifted = []
        for x in allowed:
            for lo, hi in ((0, w), (q - w, q - 1)):
                start = max(0, ceil_div(lo - x, period))
                stop = min(q // period, (hi - x) // period + 1)
                for t in range(start, stop):
                    lifted.append(x + t * period)
        period, allowed = q, lifted
    return period, allowed


def clip(windows, q, shift, w):
    for lo, hi in windows:
        first = ceil_div(lo - shift - w, q)
        last = (hi - shift + w) // q
        for t in range(first, last + 1):
            center = shift + t * q
            yield max(lo, center - w), min(hi, center + w)


def first_hit(height, radius, reverse, depths):
    a, b = radius.numerator, radius.denominator
    shifts = (0, 1, 1) if reverse else (1, 0, 0)
    primes = (2, 3, 5)
    (A, u), (B, v), (C, w) = [
        residues(p, d, a, b) for p, d in zip(primes, depths)
    ]
    ab = A * B
    step = ab * C
    inv_a = pow(A, -1, B)
    inv_ab = pow(ab, -1, C)
    tail = [((z + shifts[2]) * inv_ab) % C for z in w]
    classes = []
    for x in u:
        x = (x + shifts[0]) % A
        for y in v:
            xy = x + A * (((y + shifts[1] - x) * inv_a) % B)
            classes.extend(
                xy + ab * ((z - xy * inv_ab) % C) for z in tail
            )
    classes.sort()

    remaining = []
    for p, shift, depth in zip(primes, shifts, depths):
        j = depth + 1
        while a * (q := p ** (j * j)) <= b * (height + 1):
            remaining.append((q, shift, (a * q - 1) // b))
            j += 1
    windows = [(2, height + 1)] if reverse else [(0, height)]
    low = []
    for q, shift, width in sorted(remaining, reverse=True):
        if q >= 10**11:
            windows = list(clip(windows, q, shift, width))
        else:
            low.append((q, shift, width))
    low.reverse()

    for lo, hi in windows:
        for t in range(lo // step, hi // step + 1):
            base = t * step
            start = bisect_left(classes, lo - base)
            stop = bisect_right(classes, hi - base)
            for i in range(start, stop):
                x = base + classes[i]
                for q, shift, width in low:
                    z = (x - shift) % q
                    if min(z, q - z) > width:
                        break
                else:
                    return 1 - x if reverse else x
    return None


def prime_norm(z, p):
    z = abs(z)
    peak = Fraction(0)
    j = 1
    while True:
        q = p ** (j * j)
        if z * peak.denominator <= q * peak.numerator:
            return peak
        a = z % q
        peak = max(peak, Fraction(min(a, q - a), q))
        j += 1


def norms(k):
    return prime_norm(k - 1, 2), prime_norm(k, 3), prime_norm(k, 5)


if __name__ == "__main__":
    k = -14057403874393228150222683135
    h = 3914458306129929505181663745
    error = Fraction(21611019521, 1099511627776)
    assert norms(k) == (
        Fraction(1, 64),
        Fraction(50346541135703491943, 2954312706550833698643),
        Fraction(50752758169861001567877,
                 2910383045673370361328125),
    )
    assert max(norms(k)) == norms(k)[2] < Fraction(1, 57)
    assert max(norms(h)) == error < Fraction(1, 50)
    cases = [
        (abs(k), Fraction(1, 57), (None, k)),
        (h, Fraction(1, 50), (h, None)),
        (2*h, Fraction(99, 100)*error, (None, None)),
    ]
    for depths in ((4, 4, 2), (5, 3, 2)):
        for height, radius, expected in cases:
            found = tuple(first_hit(height, radius, rev, depths)
                          for rev in (False, True))
            assert found == expected, (depths, radius, found)
            print(depths, radius, found, flush=True)
