# PGsix: exact check of Proposition prop:tpfails (P = primes 1 mod 4, T_P = odd integers with a prime
# factor outside P). Part A: all prime factors of 4^i + 9^j (1 <= i, j <= 12) are 1 mod 4 (or the sum is
# odd with no prime factor 3 mod 4), so none of these sums lies in 2Z u T_P. Part B: the facts about T_P
# used in the discussion after the proposition, for |n| <= 10^5.

def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f

def in_T(n):
    """odd n with a prime factor outside P = {primes 1 mod 4}; the prime 2 does not occur for odd n."""
    if n % 2 == 0:
        return False
    return any(p % 4 == 3 for p in factor(abs(n)))

bad = 0
for i in range(1, 13):
    for j in range(1, 13):
        s = 4 ** i + 9 ** j
        assert s % 2 == 1
        fs = factor(s)
        if any(p % 4 == 3 for p in fs):
            bad += 1
print("4^i + 9^j, 1 <= i, j <= 12: %d of 144 sums have a prime factor 3 mod 4 (so lie in T_P)" % bad)
assert all(in_T(9 ** j) for j in range(1, 30)), "Y is in T_P"
print("9^j lies in T_P for j = 1..29 (divisible by 3)")

N = 10 ** 5
T = [n for n in range(1, N + 1, 2) if in_T(n)]
tset = set(T)
assert all(n in tset for n in range(3, N + 1, 4)), "every positive n = 3 mod 4 is in T_P"
print("every positive n = 3 (mod 4) up to 10^5 is in T_P; -5 is not in T_P:", not in_T(-5), "; 5 is not in T_P:", not in_T(5))
print("largest gap between consecutive positive elements of T_P up to 10^5: %d" % max(b - a for a, b in zip(T, T[1:])))
for d in (3, 5, 7, 9, 13):
    cnt = sum(1 for n in T[:3000] if not in_T(d * n))
    print("d = %d: t in T_P (first 3000 elements) with d*t not in T_P: %d" % (d, cnt))
