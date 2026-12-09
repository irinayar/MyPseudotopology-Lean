"""Circuits of T_q(n) = (qn+1)/2^v and U_q(n) = (qn-1)/2^v, q odd >= 3: k odd steps x -> (q x +- 1)/2 in a row
(each intermediate value odd), then l >= 0 halvings back to n (for T_q l >= 1 is forced when k >= 1).

T_q: 2^k (x_k + c) = q^k (n + c), c = 1/(q-2); x_k = 2^l n gives (q-2) n D = q^k - 2^k with D = 2^(k+l) - q^k > 0.
U_q: 2^k (x_k - c) = q^k (n - c);              gives (q-2) n D = q^k - 2^k with D = q^k - 2^(k+l) > 0.
So D is odd, divides q^k - 2^k, hence 2^k (2^l - 1), hence 2^l - 1: D < 2^l (l >= 1).
This bounds l to a window; every candidate (k, l) is tested exactly (integer n, then direct simulation of the run).
Usage: python -I circuits_q.py q kmax
"""
import sys
q, kmax = int(sys.argv[1]), int(sys.argv[2])
def run_ok(n, k, l, sign):
    x = n
    for _ in range(k):
        if x % 2 == 0:
            return False
        t = q * x + sign
        if t % 2:
            return False
        x = t // 2
    # now exactly l halvings back to n, with x odd only at the end
    for _ in range(l):
        if x % 2:
            return False
        x //= 2
    return x == n and x % 2 == 1
found = {+1: [], -1: []}
for k in range(1, kmax + 1):
    qk, tk = q ** k, 2 ** k
    for sign in (+1, -1):
        # window for l: both maps need 2^(k+l) within 2^l of q^k, so k + l is floor or ceil of log2(q^k)
        e = qk.bit_length() - 1          # 2^e <= q^k < 2^(e+1)
        cands = range(max(0, e - k - 2), e - k + 3)
        for L in cands:
            D = (2 ** (k + L) - qk) if sign == 1 else (qk - 2 ** (k + L))
            if D <= 0:
                continue
            num = qk - tk
            if num % ((q - 2) * D):
                continue
            n = num // ((q - 2) * D)
            if n >= 1 and n % 2 == 1 and run_ok(n, k, L, sign):
                found[sign].append((n, k, L))
for sign, name in ((+1, "T_q (qn+1)"), (-1, "U_q (qn-1)")):
    print("q =", q, name, "circuits with k <=", kmax, ":", sorted(set(found[sign])))
