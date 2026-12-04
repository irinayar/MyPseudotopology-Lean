"""Check of the 124-column matrix figures, written anew.  Usage: python -I matrix_bound.py MATRIX.json"""
import hashlib
import json
import sys
sys.set_int_max_str_digits(100000)
from fractions import Fraction
from math import gcd

raw = open(sys.argv[1], "rb").read()
print("sha256", hashlib.sha256(raw).hexdigest())
d = json.loads(raw)
D = int(d["D"])
sel = d["selected_digits"]
w = [int(x["prime"]) ** ((int(x["j"]) - 1) ** 2) for x in sel]
J = [int(x["prime"]) ** (2 * int(x["j"]) - 1) // D for x in sel]
rows = [[int(v) for v in r] for r in d["basis"]]
dots = [sum(a * b for a, b in zip(r, w)) for r in rows]
zero = [r for r, s in zip(rows, dots) if s == 0]
other = [(i, s) for i, s in enumerate(dots) if s != 0]
Q = int(d["Q"])
print("rows", len(rows), "columns", len(w), "zero dot products", len(zero))
print("other rows (index, dot/Q, dot%Q)", [(i, s // Q, s % Q) for i, s in other])
print("gcd of weights", gcd(*w), "all J positive", all(x > 0 for x in J))


def rank_mod(m, p):
    m = [[x % p for x in r] for r in m]
    rank = 0
    for j in range(len(m[0])):
        k = next((i for i in range(rank, len(m)) if m[i][j]), None)
        if k is None:
            continue
        m[k], m[rank] = m[rank], m[k]
        inv = pow(m[rank][j], -1, p)
        for i in range(rank + 1, len(m)):
            f = m[i][j] * inv % p
            if f:
                m[i] = [(a - f * b) % p for a, b in zip(m[i], m[rank])]
        rank += 1
    return rank


print("rank of the zero rows mod 1009", rank_mod(zero, 1009))
S, col = max((Fraction(sum(abs(r[j]) for r in zero), 2 * J[j]), j) for j in range(len(w)))
print("S =", S, "column", col, "prime", sel[col]["prime"], "j", sel[col]["j"])
print("S < 68/10000:", S < Fraction(68, 10000), " 4S/D < 272/10^19:", 4 * S / D < Fraction(272, 10 ** 19))
A = max(2 ** 10201, 3 ** 6400)
v = 4 * S * A / D
X = -((-v.numerator) // v.denominator)
print("A is 2^10201:", A == 2 ** 10201, " bits of X", X.bit_length(), " X//12 >= 2^10142:", X // 12 >= 2 ** 10142)
