"""Cycles of n -> (q n + 1)/2^v on the odd positive integers for q = 3, 5, 7, 9 among odd starts below 20000 (orbits stopped above 10^15),
with A (odd elements), L (halvings) and the side of L/A relative to log2 q: prod(q + 1/n_i) = 2^L forces 2^L > q^A, so L/A > log2 q
(TwoPrimesVI, question on 2^L - 3^A, item (e)). Finite search; orbits that grow past the cap are not followed."""
from math import log

CAP = 10 ** 15
for q in (3, 5, 7, 9):
    x = log(q) / log(2)
    cyc = {}
    for s in range(1, 20001, 2):
        n, seen, path = s, set(), []
        while n not in seen and n < CAP:
            seen.add(n)
            path.append(n)
            m = q * n + 1
            while m % 2 == 0:
                m //= 2
            n = m
        if n < CAP and n in seen:
            c = path[path.index(n):]
            cyc[min(c)] = c
    for k in sorted(cyc):
        c = cyc[k]
        A = len(c)
        L = sum(((q * n + 1) & -(q * n + 1)).bit_length() - 1 for n in c)
        print("q = %d: least %d, A = %d, L = %d, L/A = %.6f %s log2 q = %.6f, 2^L - q^A = %d"
              % (q, k, A, L, L / A, ">" if L / A > x else "<", x, 2 ** L - q ** A))
