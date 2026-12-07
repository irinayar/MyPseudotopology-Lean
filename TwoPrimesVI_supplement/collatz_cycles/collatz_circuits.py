"""Circuits of the 3x+1 map (Steiner's 1-cycles) and 2^L - 3^A.

With T(n) = (3n+1)/2 for odd n and n/2 for even n, a circuit is k odd steps in a row followed by l halvings back to n.
k odd steps from n give (3/2)^k (n+1) - 1; then n (2^(k+l) - 3^k) = 3^k - 2^k. As D = 2^(k+l) - 3^k is odd and divides
3^k - 2^k, it divides 2^(k+l) - 2^k = 2^k (2^l - 1), hence divides 2^l - 1; so 0 < D <= 2^l - 1. For k >= 2 this allows only the least l
with 2^(k+l) > 3^k (a larger l gives D >= 2^(k+l-1) > 2^l), and for k = 1 only l = 1.
Then delta = (k+l) ln2 - k ln3 satisfies 0 < delta < ln(1 + 2^l/3^k) < 2^l/3^k = e^delta 2^(-k) < 2^(1-k).
For k <= 10^12 one has k*delta >= 0.012291 (best approximations from above, collatz_cycle_offsets.py), which contradicts
delta < 2^(1-k) as soon as 0.012291/k >= 2^(1-k), that is for k >= 11. This program checks k = 1..2000 exactly with integers."""

found = []
for k in range(1, 2001):
    t3, t2k = 3 ** k, 2 ** k
    l = 1
    while 2 ** (k + l) <= t3:
        l += 1
    D = 2 ** (k + l) - t3
    if (t3 - t2k) % D == 0:
        found.append((k, l, (t3 - t2k) // D))
print("circuits (k odd steps, l halvings, start n) with k <= 2000:", found)
first = min(k for k in range(2, 200) if all(0.012291 / j >= 2.0 ** (1 - j) for j in range(k, 200)))
print("0.012291/k >= 2^(1-k) holds for all k >=", first)
