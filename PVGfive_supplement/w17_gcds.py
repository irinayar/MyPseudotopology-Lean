"""For the primes p with w >= 17 found by w17_primes.py: gcds g(a,b) with a = ord_p(2) * j, b = ord_p(3) (all j <= JMAX) computed by modular reduction, with own (v,w) and the expected number of coincidences lambda."""
import sys
sys.path.insert(0, ".")
from math import gcd
from gcdclass import order_dividing, vp
PR = [(12451841, 9728, 12451840), (82444289, 151552, 82444288), (3539599361, 54010, 3539599360), (5733744641, 81920, 1146748928),
      (331578474497, 343016, 331578474496), (1052508161, 102784, 1052508160), (150667264001, 4750, 150667264000)]
JMAX = int(sys.argv[1])
for p, o2p, o3p in PR:
    best = None
    for j in range(1, JMAX + 1):
        a, b = o2p * j, o3p
        m = (1 << a) - 1
        g = gcd(m, (pow(3, b, m) - 1) % m)
        o2, o3 = order_dividing(2, g, a), order_dividing(3, g, b)
        L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
        v, w = vp(L, 3), vp(L, 2)
        lam = (o2 * o2 / (2.0 * 3 ** (v + 1))) * (o3 * o3 / (2.0 * 2 ** (w + 2))) / g
        if best is None or lam < best[0]:
            best = (lam, j, a, b, g.bit_length(), v, w, o2, o3)
    print("p", p, "best lambda %.3g" % best[0], "j", best[1], "a", best[2], "b", best[3], "g bits", best[4], "v,w", best[5], best[6], "ord", best[7], best[8], flush=True)
