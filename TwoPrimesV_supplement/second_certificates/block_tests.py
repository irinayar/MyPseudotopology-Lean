"""A finite test of the block inequality  h^2 S_j <= (j+h-1)^2 S_h  on cyclic groups.

S_l is the sum over i of the square of w_i + ... + w_(i+l-1) (indices modulo m), with the weights
w_i = (i^2 + 3i + 7) mod 11.  Moduli m = 2..31, all j, h = 1..12.  Usage: python -I block_tests.py
"""
count = failures = 0
for m in range(2, 32):
    w = [(i * i + 3 * i + 7) % 11 for i in range(m)]
    s = {}
    for length in range(1, 13):
        s[length] = sum(sum(w[(i + k) % m] for k in range(length)) ** 2 for i in range(m))
    for h in range(1, 13):
        for j in range(1, 13):
            count += 1
            failures += h * h * s[j] > (j + h - 1) ** 2 * s[h]
print("tests", count, "failures", failures)
