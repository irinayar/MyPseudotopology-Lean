"""
For each of the eighteen known n=3 exceptions (a,b,c), tests three CRT-based
infinite families of much larger triples against the exclusion tests for g,
g' and g'' -- by residue only, never by computing the actual astronomically
large integer t_k = 2^n_k - S_k.

Family 1 (g'-shift): n_k = 3 + 166045788*k, exponents (a+228k, b+228k, c+228k+114).
  Proven (separately, see PVGsix.tex) to give t_k == t (mod g') for every k>=1.
Family 2 (g-shift): n_k = 3 + 13122*k, exponents (a+4374k, b+4374k, c+4374k).
  Proven to give t_k == t (mod g) for every k>=1.
Family 3 (combined): n_k = 3 + 166045788*k, exponents (a+Lk, b+Lk, c+Lk+L) with
  L = lcm(4374,114) = 83106. For EVEN k only, this single construction is
  proven to give t_k == t (mod g) AND (mod g') at once (L = 2 mod 4 means the
  mod-16 toggle g' needs only lands right for even k; odd k cancels it).

Run this file's __main__ to reproduce: all three families pass g and g' (as
proven), and in every case tried here (k = 1,2 for families 1-2; k = 2,4 for
family 3), are ALSO not excluded by g'' -- an explicit infinite family evading
all three moduli at once. This is not a new exception to any bounded-|t|
theorem in PVGsix.tex: every t_k here has |t_k| on the order of
2**(3+166045788*k), far outside any range ever censused.
"""
import math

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


G_SMALL = 14146707990909081931
G_PRIME = 74578297944336277
G_PP = 9431603708984042054694757

L_GP = 228          # ternary period for g'-only shift
L_G = 4374          # ternary period for g-only shift
L_COMBINED = 83106  # lcm(4374, 114): ternary period for BOTH g and g'
BIN_SHIFT_GP = 166045788   # binary period for g' (also used, combined, for g)
BIN_SHIFT_G = 13122        # binary period for g only

TRIPLES = [(10,10,10),(11,11,11),(11,11,12),(11,11,13),(11,11,14),(11,12,12),
 (11,12,13),(11,12,14),(11,13,13),(11,13,14),(11,14,14),(12,12,12),(12,12,13),
 (12,12,14),(12,13,13),(12,13,14),(13,13,13),(13,13,14)]


def t_mod(n, a, b, c, mod):
    return (pow(2, n, mod) - (pow(3, a, mod) + pow(3, b, mod) + pow(3, c, mod))) % mod


def run():
    Sg = setup13(G_SMALL)
    Sgp = setup13_big(G_PRIME)
    Sgpp = setup13_big_known(G_PP, 35303625630, 72)

    BIGMOD = G_SMALL * G_PRIME * G_PP * (3**40) * (2**40)

    print("Sanity check at k=0 (known base cases: pass g, pass g', excluded by g''):")
    all_ok = True
    for (a, b, c) in TRIPLES:
        tk = t_mod(3, a, b, c, BIGMOD)
        exc_g = test_t13(tk, Sg)
        exc_gp = test_t13_big(tk, Sgp)
        exc_gpp = test_t13_big_known(tk, Sgpp)
        if exc_g or exc_gp or not exc_gpp:
            all_ok = False
    print("  matches known result (pass/pass/excluded) for all 18:", all_ok)

    # The three families, k as noted in the module docstring.
    families = [
        ("g'-shift",   [1, 2], lambda a,b,c,k: (3+BIN_SHIFT_GP*k, a+L_GP*k, b+L_GP*k, c+L_GP*k+114)),
        ("g-shift",    [1, 2], lambda a,b,c,k: (3+BIN_SHIFT_G*k,  a+L_G*k,  b+L_G*k,  c+L_G*k)),
        ("combined",   [2, 4], lambda a,b,c,k: (3+BIN_SHIFT_GP*k, a+L_COMBINED*k, b+L_COMBINED*k, c+L_COMBINED*k+L_COMBINED)),
    ]
    for name, ks, build in families:
        print(f"\n=== {name} family ===")
        for k in ks:
            all_pass_g = all_pass_gp = all_exc_gpp = True
            for (a, b, c) in TRIPLES:
                n_k, a_k, b_k, c_k = build(a, b, c, k)
                tk = t_mod(n_k, a_k, b_k, c_k, BIGMOD)
                exc_g = test_t13(tk, Sg)
                exc_gp = test_t13_big(tk, Sgp)
                exc_gpp = test_t13_big_known(tk, Sgpp)
                if exc_g: all_pass_g = False
                if exc_gp: all_pass_gp = False
                if not exc_gpp: all_exc_gpp = False
            print(f"k={k}: all pass g={all_pass_g}, all pass g'={all_pass_gp}, all excluded by g''={all_exc_gpp}")


if __name__ == "__main__":
    run()
