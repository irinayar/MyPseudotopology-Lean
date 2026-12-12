import sys
sys.path.insert(0, ".")
from math import gcd
from gcdclass import order_dividing, vp
a, b = int(sys.argv[1]), int(sys.argv[2])
m = 3 ** b - 1
r = (pow(2, a, m) - 1) % m
g = gcd(m, r) if r else m
o2, o3 = order_dividing(2, g, a), order_dividing(3, g, b)
L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
v, w = vp(L, 3), vp(L, 2)
O = 2 * 3 ** v
P2 = o2 * O // gcd(o2, O); P3 = o3 * 2 ** w // gcd(o3, 2 ** w)
nA = P2 * P2 / (2.0 * 3 ** (v + 1)); nB = P3 * P3 / (2.0 * 2 ** (w + 2))
print("g", g, "bits", g.bit_length(), "o2", o2, "o3", o3, "v,w", v, w, "v',w'", vp(o2, 3), max(1, vp(o3, 2)), "P2,P3", P2, P3, "nA %.3g nB %.3g lambda %.3g cost %.3g" % (nA, nB, nA * nB / g, min(nA * P3, nB * P2)))
