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

def setup13_big_known(g, ord2, ord3):
    L = math.lcm(2, ord2, ord3)
    v = v3(L); w = v2(L)
    threeV1 = 3**(v+1); twoW2 = 2**(w+2)
    ord3w = order_mod_n(3, twoW2) if twoW2 > 1 else 1
    ord3true = ord3 * ord3w // math.gcd(ord3, ord3w)
    phi3V = 2*3**v
    assert ord2 % phi3V == 0, (ord2, phi3V)
    nblocks = ord2 // phi3V
    byxm0 = {}
    x = 1
    for n0 in range(phi3V):
        if x not in byxm0:
            byxm0[x] = n0
        x = (x*2) % threeV1
    assert len(byxm0) == phi3V
    base_g = pow(2, phi3V, g)
    cyc3 = []
    yg = 1; ym = 1
    for _ in range(ord3true):
        cyc3.append((yg, ym))
        yg = (yg*3) % g; ym = (ym*3) % twoW2
    PAIRSUM = set()
    n = len(cyc3)
    for i in range(n):
        yi_g, yi_m = cyc3[i]
        for j in range(i, n):
            yj_g, yj_m = cyc3[j]
            PAIRSUM.add(((yi_g+yj_g) % g, (yi_m+yj_m) % twoW2))
    return dict(g=g, v=v, w=w, threeV1=threeV1, twoW2=twoW2, byxm0=byxm0,
                base_g=base_g, nblocks=nblocks, cyc3=cyc3, PAIRSUM=PAIRSUM)

def test_t13_big(t, S):
    g = S['g']; threeV1 = S['threeV1']; twoW2 = S['twoW2']
    byxm0 = S['byxm0']; base_g = S['base_g']; nblocks = S['nblocks']
    cyc3 = S['cyc3']; PAIRSUM = S['PAIRSUM']
    need_xm = t % threeV1
    n0 = byxm0.get(need_xm)
    if n0 is None:
        return True
    xg0 = pow(2, n0, g)
    need_total_m8 = (-t) % twoW2
    tg = t % g
    xg = xg0
    for _ in range(nblocks):
        need_total_g = (xg - tg) % g
        for (yg3, ym3) in cyc3:
            need_pair_g = (need_total_g - yg3) % g
            need_pair_m8 = (need_total_m8 - ym3) % twoW2
            if (need_pair_g, need_pair_m8) in PAIRSUM:
                return False
        xg = (xg * base_g) % g
    return True

gpp = 9431603708984042054694757
t0 = time.time()
S = setup13_big_known(gpp, 35303625630, 72)
print('v,w=', S['v'], S['w'], 'nblocks=', S['nblocks'], 'cyc3len=', len(S['cyc3']), 'setup time', time.time()-t0)

exceptions = [-9743077, -7971607, -6908725, -6554431, -5845843, -5491549, -5137255, -4782961, -3720079, -3365785]
t0 = time.time()
for t in exceptions:
    excluded = test_t13_big(t, S)
    print(t, 'excluded by gpp:', excluded)
print('test time', time.time()-t0)
