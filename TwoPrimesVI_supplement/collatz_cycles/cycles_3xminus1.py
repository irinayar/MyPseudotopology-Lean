"""Cycles of n -> (3n-1)/2^v (the 3x+1 map on negative integers) among odd starting values below 2*10^5, with A (odd elements),
L (halvings), the side of L/A relative to log2 3 and 2^L - 3^A (TwoPrimesVI, question on 2^L - 3^A, item (d))."""
from math import log

x = log(3) / log(2)
cyc = set()
for s in range(1, 200001, 2):
    n, path, st = s, [], set()
    while n not in st and n < 10 ** 12:
        st.add(n)
        path.append(n)
        m = 3 * n - 1
        while m % 2 == 0:
            m //= 2
        n = m
        if n < s:
            break
    if n in st:
        c = tuple(path[path.index(n):])
        cyc.add((min(c), c))
for k, c in sorted(cyc):
    A = len(c)
    L = sum(((3 * n - 1) & -(3 * n - 1)).bit_length() - 1 for n in c)
    print("smallest", k, "A", A, "L", L, "L/A", L / A, "below log2 3" if L / A < x else "above log2 3", "2^L - 3^A =", 2 ** L - 3 ** A)
