import sys
sys.path.insert(0, ".")
from math import gcd
from gcdclass import order_dividing, vp
a, b = 346057373088, 15309
m = 3 ** b - 1
r = (pow(2, a, m) - 1) % m
g = gcd(m, r)
o2, o3 = order_dividing(2, g, a), order_dividing(3, g, b)
L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
v, w = vp(L, 3), vp(L, 2)
O = 2 * 3 ** v
P2 = o2 * O // gcd(o2, O); P3 = o3 * 2 ** w // gcd(o3, 2 ** w)
print("g", g, "bits", g.bit_length(), "o2", o2, "o3", o3, "v,w", v, w, "P2", P2, "P3", P3, "elements per class", P2 // O)
nA = P2 // O
tri = P3 ** 3 / 6.0 / 2 ** (w + 2)
print("triple sums per class ~ %.3g, lambda ~ %.3g" % (tri, nA * tri / g))
