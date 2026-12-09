# PGsix: exact check of Example ex:densityone.
# T = odd integers outside the intervals +-[2^k+1-2k, 2^k+1), k >= 4.
# Checks: the intervals are disjoint; y_k = 2^k+1 is in T; no element of T lies in (y_k - 2k, y_k);
# the number of odd integers of [-N, N] missing from T, compared with (log2 N)^2; symmetry T = -T.
import math
K = 60
blocks = [(2**k + 1 - 2 * k, 2**k + 1) for k in range(4, K + 1)]
for (l1, r1), (l2, r2) in zip(blocks, blocks[1:]):
    assert r1 <= l2, (l1, r1, l2, r2)
def removed(n):
    m = abs(n)
    return any(l <= m < r for l, r in blocks)
def in_T(n):
    return n % 2 != 0 and not removed(n)
for k in range(4, 30):
    y = 2**k + 1
    assert in_T(y) and in_T(-y)
    assert not any(in_T(n) for n in range(y - 2 * k + 1, y))
    assert not any(in_T(n) for n in range(-y + 1, -y + 2 * k))
print("blocks k = 4..%d disjoint; y_k = 2^k+1 in T with no element of T in (y_k-2k, y_k), k = 4..29, and the mirror images" % K)
for N in [10**3, 10**4, 10**5, 10**6]:
    odd_total = sum(1 for n in range(-N, N + 1) if n % 2)
    miss = sum(1 for n in range(-N, N + 1) if n % 2 and removed(n))
    print("N = %d: %d of %d odd integers missing from T (fraction %.6f; (log2 N)^2 = %.1f)" % (N, miss, odd_total, miss / odd_total, math.log2(N) ** 2))
