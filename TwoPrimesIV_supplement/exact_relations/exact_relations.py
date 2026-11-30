"""Exact arithmetic checks on the published 124-digit matrix for D = 10^15 (primes 2 and 3).

Usage: python -I exact_relations.py <matrix.json>
Digit number k of the prime l has weight l^((k-1)^2) and J = floor(l^(2k-1)/D)."""
import hashlib, json, sys
from fractions import Fraction

sys.set_int_max_str_digits(0)
raw = open(sys.argv[1], "rb").read()
print("sha256", hashlib.sha256(raw).hexdigest())
data = json.loads(raw)
print("keys", list(data))
D = data["D"]
Q = data["Q"]
rows = [[int(x) for x in row] for row in data["basis"]]
assert D == 10**15 and Q == 3**6400

# digits 36..101 of the prime 2 and 23..80 of the prime 3; find their order in the file
two = [(2, k) for k in range(36, 102)]
three = [(3, k) for k in range(23, 81)]
chosen = None
for name, digits in (("2 then 3", two + three), ("3 then 2", three + two)):
    w = [l ** ((k - 1) ** 2) for l, k in digits]
    products = [sum(b * x for b, x in zip(row, w)) for row in rows]
    if all(p % Q == 0 for p in products):
        chosen = (name, digits, w, products)
        break
assert chosen, "no digit order fits"
name, digits, w, products = chosen
J = [l ** (2 * k - 1) // D for l, k in digits]
assert min(J) >= 1
zero = [i for i, p in enumerate(products) if p == 0]
print("file digits", data["selected_digits"][:2], "...", data["selected_digits"][-2:])
assert [int(x) for x in data["weights"]] == w
print("order", name, "| exact zero rows", len(zero), "| other products", [p // Q for p in products if p != 0])
R = [rows[i] for i in zero]
h = len(w)
assert len(R) == h - 1

def show(label, x):
    print(label, "%.20e" % x.numerator.__truediv__(x.denominator))

eta_R = max(sum(Fraction(abs(row[j]), J[j]) for j in range(h)) for row in R)
sigma = max(Fraction(sum(abs(row[j]) for row in R), 2 * J[j]) for j in range(h))
show("eta_R", eta_R)
print("90*eta_R < 1:", 90 * eta_R < 1)
show("sigma", sigma)
print("sigma fraction", sigma.numerator, "/", sigma.denominator)
print("sigma < 0.0068:", sigma < Fraction(68, 10000))
A = max(2 ** (101 ** 2), 3 ** (80 ** 2))
eps = 4 * sigma / D
H = 4 * sigma * A / D
X = -(-H.numerator // H.denominator)
show("epsilon", eps)
print("epsilon < 2.72e-17:", eps < Fraction(272, 10**19))
print("A is the power of", 2 if A == 2 ** (101 ** 2) else 3)
print("X bit length", X.bit_length(), "| X//12 >= 2^10142:", X // 12 >= 2 ** 10142)

# independence of the h-1 relations: rank modulo a prime
p = 65537
m = [[x % p for x in row] for row in R]
rank = 0
for col in range(h):
    piv = next((r for r in range(rank, len(m)) if m[r][col]), None)
    if piv is None:
        continue
    m[rank], m[piv] = m[piv], m[rank]
    inv = pow(m[rank][col], p - 2, p)
    for r in range(rank + 1, len(m)):
        if m[r][col]:
            f = m[r][col] * inv % p
            m[r] = [(a - f * b) % p for a, b in zip(m[r], m[rank])]
    rank += 1
print("rank of the exact relations modulo", p, ":", rank)
