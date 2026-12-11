import sys
sys.path.insert(0, ".")
from math import gcd
from gcdclass import order_dividing, vp
p, o2p, o3p = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
for j in range(1, int(sys.argv[4]) + 1):
    a, b = o2p * j, o3p
    m = (1 << a) - 1
    g = gcd(m, (pow(3, b, m) - 1) % m)
    o2, o3 = order_dividing(2, g, a), order_dividing(3, g, b)
    L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    nA = o2 * o2 / (2.0 * 3 ** (v + 1)); nB = o3 * o3 / (2.0 * 2 ** (w + 2))
    print("j", j, "a", a, "g", g, "bits", g.bit_length(), "v,w", v, w, "ord", o2, o3, "nA %.3g nB %.3g lambda %.3g" % (nA, nB, nA * nB / g))
