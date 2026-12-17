import math, time

def order_mod_n(base, n):
    o = 1
    x = base % n
    while x != 1:
        x = (x*base) % n
        o += 1
    return o

def v2(n):
    c = 0
    while n % 2 == 0:
        n //= 2; c += 1
    return c
def v3(n):
    c = 0
    while n % 3 == 0:
        n //= 3; c += 1
    return c

def setup13(g):
    ord2 = order_mod_n(2, g)
    ord3 = order_mod_n(3, g)
    L = math.lcm(2, ord2, ord3)
    v = v3(L); w = v2(L)
    threeV1 = 3**(v+1); twoW2 = 2**(w+2)
    # single term: 2^n, n=0..ord2-1 (no transient, g and threeV1 both odd)
    cyc2 = []
    xg = 1; xm = 1
    for _ in range(ord2):
        cyc2.append((xg, xm))
        xg = (xg*2) % g; xm = (xm*2) % threeV1
    # dict: xm (2^n mod 3^{v+1}) -> xg (2^n mod g); should be a bijection since 2 is primitive root mod 3^{v+1}
    byxm = {}
    for (xg_, xm_) in cyc2:
        byxm.setdefault(xm_, []).append(xg_)
    # triple term: 3^m, m = v+1 .. v+ord3 (offset v+1 so 3^m = 0 mod threeV1 eventually)
    cyc3 = []
    yg = pow(3, v+1, g); ym = pow(3, v+1, twoW2)
    for _ in range(ord3):
        cyc3.append((yg, ym))
        yg = (yg*3) % g; ym = (ym*3) % twoW2
    # pair sums of two terms of cyc3, tracked jointly (mod g, mod twoW2)
    PAIRSUM = set()
    n = len(cyc3)
    for i in range(n):
        yi_g, yi_m = cyc3[i]
        for j in range(i, n):
            yj_g, yj_m = cyc3[j]
            PAIRSUM.add(((yi_g+yj_g) % g, (yi_m+yj_m) % twoW2))
    return dict(g=g, v=v, w=w, threeV1=threeV1, twoW2=twoW2, byxm=byxm, cyc3=cyc3, PAIRSUM=PAIRSUM)

def test_t13(t, S):
    g = S['g']; threeV1 = S['threeV1']; twoW2 = S['twoW2']
    byxm = S['byxm']; cyc3 = S['cyc3']; PAIRSUM = S['PAIRSUM']
    need_xm = t % threeV1
    xgs = byxm.get(need_xm)
    if not xgs:
        return True  # excluded: condition 2 alone impossible
    need_total_m8 = (-t) % twoW2
    tg = t % g
    for xg in xgs:
        need_total_g = (xg - tg) % g
        for (yg3, ym3) in cyc3:
            need_pair_g = (need_total_g - yg3) % g
            need_pair_m8 = (need_total_m8 - ym3) % twoW2
            if (need_pair_g, need_pair_m8) in PAIRSUM:
                return False  # genuine match: not excluded
    return True  # excluded
