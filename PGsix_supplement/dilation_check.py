# PGsix: exact check of the dilation condition (Corollary cor:dilationodd) for the examples of Section 5.
# For T a set of odd integers: the number of t in T with d*t not in T should be finite for each odd d.
import math

def s2(n):
    return bin(abs(n)).count('1')

# 1. Thue-Morse odd set: T = odd n with s_2(|n|) even. d = 3, t_k = 23 + 3 * 2^k, k >= 7.
def in_tm(n):
    return n % 2 != 0 and s2(n) % 2 == 0
for k in range(7, 200):
    t = 23 + 3 * 2 ** k
    assert in_tm(t) and not in_tm(3 * t), k
print("Thue-Morse set: for k = 7..199, t_k = 23 + 3*2^k lies in T and 3*t_k does not")
N = 10 ** 6
bad = sum(1 for n in range(1, N + 1, 2) if in_tm(n) and not in_tm(3 * n))
tot = sum(1 for n in range(1, N + 1, 2) if in_tm(n))
print("odd t <= 10^6 in T with 3t not in T: %d of %d (share %.4f)" % (bad, tot, bad / tot))

# 2. sqrt(2) set: T = odd n with ||n sqrt2|| < 1/4, decided exactly; d = 3.
def quarter(n):
    r = math.isqrt(32 * n * n)
    f = r if n > 0 else -r - 1
    return f % 4
def in_sq(n):
    return n % 2 != 0 and quarter(n) in (0, 3)
bad = sum(1 for n in range(1, N + 1, 2) if in_sq(n) and not in_sq(3 * n))
tot = sum(1 for n in range(1, N + 1, 2) if in_sq(n))
print("sqrt2 set: odd t <= 10^6 in T with 3t not in T: %d of %d (share %.4f)" % (bad, tot, bad / tot))

# 3. the positive example under (S): T = odd n not of the form +-3^m. t in T and d*t = +-3^m is impossible,
#    since t divides 3^m forces t = +-3^j. Check d = 3, 5, 7, 9, 15 for t <= 10^6.
pw = {3 ** m for m in range(0, 60)}
for d in (3, 5, 7, 9, 15):
    cnt = sum(1 for n in range(1, N + 1, 2) if n not in pw and (d * n) in pw)
    print("T = odd minus {+-3^m}, d = %d: t <= 10^6 in T with d*t not in T: %d" % (d, cnt))
