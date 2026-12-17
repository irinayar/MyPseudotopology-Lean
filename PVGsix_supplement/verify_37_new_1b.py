import time
exec(open('census13_g.py').read())
exec(open('census13_big.py').read())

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
    cyc3b = []
    yg = 1; ym = 1
    for _ in range(ord3true):
        cyc3b.append((yg, ym))
        yg = (yg*3) % g; ym = (ym*3) % twoW2
    PAIRSUM2 = set()
    n = len(cyc3b)
    for i in range(n):
        yi_g, yi_m = cyc3b[i]
        for j in range(i, n):
            yj_g, yj_m = cyc3b[j]
            PAIRSUM2.add(((yi_g+yj_g) % g, (yi_m+yj_m) % twoW2))
    return dict(g=g, v=v, w=w, threeV1=threeV1, twoW2=twoW2, byxm0=byxm0,
                base_g=base_g, nblocks=nblocks, cyc3=cyc3b, PAIRSUM=PAIRSUM2)

def test_t13_big_known(t, S):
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

g_small = 14146707990909081931
gprime = 74578297944336277
gpp = 9431603708984042054694757

print('building g (small)...')
t0=time.time(); Sg = setup13(g_small); print('done', time.time()-t0)
print('building gprime (big)...')
t0=time.time(); Sgp = setup13_big(gprime); print('done', time.time()-t0)
print('building gpp (g\'\')...')
t0=time.time(); Sgpp = setup13_big_known(gpp, 35303625630, 72); print('done', time.time()-t0)

candidates = {
-903981133:(17,18,18), -817887691:(16,18,18), -789189877:(15,18,18), -779623939:(14,18,18),
-776435293:(13,18,18), -775372411:(12,18,18), -775018117:(11,18,18), -645700807:(17,17,18),
-559607365:(16,17,18), -530909551:(15,17,18), -521343613:(14,17,18), -518154967:(13,17,18),
-517092085:(12,17,18), -516737791:(11,17,18), -473513923:(16,16,18), -444816109:(15,16,18),
-435250171:(14,16,18), -432061525:(13,16,18), -430998643:(12,16,18), -430644349:(11,16,18),
-416118295:(15,15,18), -406552357:(14,15,18), -403363711:(13,15,18), -402300829:(12,15,18),
-401946535:(11,15,18), -396986419:(14,14,18), -393797773:(13,14,18), -392734891:(12,14,18),
-392380597:(11,14,18), -390609127:(13,13,18), -389546245:(12,13,18), -389191951:(11,13,18),
-388483363:(12,12,18), -388129069:(11,12,18), -387774775:(11,11,18), -387420481:(17,17,17),
-301327039:(16,17,17),
}

t0=time.time()
all_pass_g=True; all_pass_gp=True; all_exc_gpp=True
for t, triple in sorted(candidates.items()):
    exc_g = test_t13(t, Sg)
    exc_gp = test_t13_big(t, Sgp)
    exc_gpp = test_t13_big_known(t, Sgpp)
    if exc_g: all_pass_g=False
    if exc_gp: all_pass_gp=False
    if not exc_gpp: all_exc_gpp=False
    print(t, triple, 'excluded_by_g=',exc_g, 'excluded_by_gp=',exc_gp, 'excluded_by_gpp=',exc_gpp)
print('test time', time.time()-t0)
print('SUMMARY: all pass g =', all_pass_g, ' all pass gp =', all_pass_gp, ' all excluded by gpp =', all_exc_gpp)
print('count', len(candidates))
