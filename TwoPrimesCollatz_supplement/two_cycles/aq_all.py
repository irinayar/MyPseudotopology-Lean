"""All cycles with A odd elements and L halvings of T_q (qn+1) and U_q (qn-1), for EVERY odd q (no bound on q),
for fixed small A and all L <= L0.

Exact windows (TwoPrimesVII, subsec:qx1): a cycle of T_q has q^A < 2^L <= (q+1)^A; of U_q (q-1)^A <= 2^L < q^A.
Intervals (q^A,(q+1)^A] tile the positive reals, so each L fixes q:
   T_q:  q = ceil(2^(L/A)) - 1  (integer root: the largest q with q^A < 2^L),
   U_q:  q = floor(2^(L/A)) + 1  (the least q with q^A > 2^L).
Then the Bohm-Sontacchi formula  n1 * |2^L - q^A| = sum_{i=1}^A q^(A-i) 2^(V_(i-1)),  V_0=0 < V_1 < ... < V_(A-1) < L,
is solved over all increasing V_1..V_(A-1); every candidate n1 is checked by running the map A steps (exact halvings).
Cycles are reported once, by their least element; repetitions of shorter cycles (A multiple) are dropped.
Usage: python -I aq_all.py A L0
"""
import sys
from math import isqrt


def iroot(n, k):
    """floor(n^(1/k)) for n >= 0 by Newton/bisection on integers."""
    if n < 2:
        return n
    lo, hi = 1, 1 << (n.bit_length() // k + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


def step(q, n, sgn):
    x = q * n + sgn
    v = (x & -x).bit_length() - 1
    return x >> v, v


def check(q, n1, sgn, A, L):
    """run A steps from n1; True iff it returns to n1 with total L halvings, all elements odd positive."""
    n, tot = n1, 0
    seen = []
    for _ in range(A):
        if n < 1 or n % 2 == 0:
            return None
        seen.append(n)
        n, v = step(q, n, sgn)
        tot += v
    if n == n1 and tot == L and len(set(seen)) == A:
        return seen
    return None


def run(A, L0, sgn):
    out = {}
    nwin = 0
    for L in range(A, L0 + 1):
        N = 1 << L
        if sgn == 1:
            q = iroot(N, A)            # largest q with q^A <= N
            if q ** A == N:
                q -= 1                 # need q^A < 2^L (2^L = q^A only for A | L with q a power of 2)
            if not (q ** A < N <= (q + 1) ** A):
                continue
            d = N - q ** A
        else:
            q = iroot(N, A) + 1        # least q with q^A > 2^L
            if not ((q - 1) ** A <= N < q ** A):
                continue
            d = q ** A - N
        if q < 3 or q % 2 == 0:
            continue
        nwin += 1
        pw = [1 << j for j in range(L + 1)]
        qp = [q ** j for j in range(A)]
        found = set()

        # Terms: i=1 : q^(A-1) * 2^0 ; i=2..A : q^(A-i) 2^(V_(i-1)).  Build with explicit recursion:
        def rec2(i, Vprev, S):
            # add term i (i>=2) which uses V_(i-1) > Vprev
            if i > A:
                if S % d == 0:
                    n1 = S // d
                    if n1 >= 1 and n1 % 2 == 1:
                        seq = check(q, n1, sgn, A, L)
                        if seq:
                            found.add(min(seq))
                return
            hi = L - (A - i)           # V_(i-1) must leave A-i more values below L : V_(i-1) <= L-1-(A-i)
            for V in range(Vprev + 1, hi):
                rec2(i + 1, V, S + qp[A - i] * pw[V])

        rec2(2, 0, qp[A - 1])
        for m in sorted(found):
            out.setdefault((q, L), []).append(m)
    return out, nwin


if __name__ == "__main__":
    A, L0 = int(sys.argv[1]), int(sys.argv[2])
    for sgn, name in ((1, "T_q (qn+1)"), (-1, "U_q (qn-1)")):
        out, nwin = run(A, L0, sgn)
        print(f"A={A} L<={L0} {name}: windows with odd q: {nwin}")
        for (q, L), ms in sorted(out.items()):
            # a cycle with A' | A elements repeated shows up as the same least element; report raw
            shown = [m if m.bit_length() < 80 else f"<{m.bit_length()} bits>" for m in ms]
            qs = q if q.bit_length() < 80 else f"<{q.bit_length()} bits>"
            print(f"   q={qs} L={L} least elements: {shown}")
