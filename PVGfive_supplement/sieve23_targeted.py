"""Targeted moduli M = 2^j 3^i p for the sieve of sieve23.py.

For large exponents n >= j, m >= i:
  mod 2^j : 2^n = 0, so 3^m = -t mod 2^j  -> m in a fixed class mod 2^(j-2) (if solvable)
  mod 3^i : 3^m = 0, so 2^n =  t mod 3^i  -> n in a fixed class mod 2*3^(i-1) (if solvable)
  mod p   : 2^n - 3^m = t mod p with n, m in those classes.
We take j = v2(p-1)+3 and i = v3(p-1)+2 (larger j, i do not shrink the sets mod p further) and test
whether some pair survives.  A t that fails is excluded by M = 2^j 3^i p.
Usage: python -I sieve23_targeted.py PMAX t1 t2 ...
"""
import sys


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def v(n, q):
    k = 0
    while n % q == 0:
        n //= q
        k += 1
    return k


def class_mod_pow2(t, j):
    """m mod 2^(j-2) with 3^m = -t mod 2^j, or None."""
    mod = 1 << j
    target = (-t) % mod
    period = max(1, 1 << (j - 2))
    x = 1
    for m in range(period):
        if x == target:
            return m, period
        x = x * 3 % mod
    return None


def class_mod_pow3(t, i):
    """n mod 2*3^(i-1) with 2^n = t mod 3^i, or None."""
    mod = 3 ** i
    target = t % mod
    period = 2 * 3 ** (i - 1)
    x = 1
    for n in range(period):
        if x == target:
            return n, period
        x = x * 2 % mod
    return None


def test(t, p):
    j = v(p - 1, 2) + 3
    i = v(p - 1, 3) + 2
    cm = class_mod_pow2(t, j)
    cn = class_mod_pow3(t, i)
    if cm is None or cn is None:
        return False, (j, i)
    m0, pm = cm
    n0, pn = cn
    # residues of 2^n mod p for n = n0 + pn*k, and 3^m mod p for m = m0 + pm*k
    a = pow(2, n0, p)
    step = pow(2, pn, p)
    A = set()
    x = a
    while x not in A:
        A.add(x)
        x = x * step % p
    b = pow(3, m0, p)
    stepb = pow(3, pm, p)
    B = set()
    y = b
    while y not in B:
        B.add(y)
        y = y * stepb % p
    tp = t % p
    if len(A) <= len(B):
        ok = any(((x - tp) % p) in B for x in A)
    else:
        ok = any(((y + tp) % p) in A for y in B)
    return ok, (j, i)


def main():
    pmax = int(sys.argv[1])
    ts = [int(a) for a in sys.argv[2:]]
    ps = [p for p in primes_upto(pmax) if p > 3]
    for t in ts:
        killer = None
        for p in ps:
            ok, (j, i) = test(t, p)
            if not ok:
                killer = (p, j, i, (2 ** j) * (3 ** i) * p)
                break
        print(t, "excluded by p=%d j=%d i=%d M=%d" % killer if killer else "survives all p <= %d" % pmax, flush=True)


if __name__ == "__main__":
    main()
