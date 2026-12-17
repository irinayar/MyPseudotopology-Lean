import itertools, math, time

def mult_order(a, n):
    k = 1
    x = a % n
    while x != 1:
        x = (x * a) % n
        k += 1
    return k

def strip2(n):
    c = 0
    while n % 2 == 0:
        n //= 2; c += 1
    return c

def strip3(n):
    c = 0
    while n % 3 == 0:
        n //= 3; c += 1
    return c

gpp = 9431603708984042054694757
ord2_known = 35303625630
ord3_known = 72

t0 = time.time()
L = math.lcm(2, ord2_known, ord3_known)
V = strip3(L)
W = strip2(L)
MOD3 = 3 ** (V + 1)
MOD2 = 2 ** (W + 2)

# period of 3 modulo MOD2, computed independently
per3 = mult_order(3, MOD2) if MOD2 > 1 else 1
true_ord3 = ord3_known * per3 // math.gcd(ord3_known, per3)

# class of 2^n mod MOD3: build via itertools-based accumulation, store ALL n with a given class
classes = {}
val = 1
PHI = 2 * (3 ** V)
for n in range(PHI):
    classes.setdefault(val, []).append(n)
    val = (val * 2) % MOD3
assert len(classes) == PHI

step = pow(2, PHI, gpp)
nsteps = ord2_known // PHI

# triple-sum table built via combinations_with_replacement, keyed on (mod gpp, mod MOD2) pair sum
triple = []
yg, ym = 1, 1
for _ in range(true_ord3):
    triple.append((yg, ym))
    yg = (yg * 3) % gpp
    ym = (ym * 3) % MOD2

pairsums = set()
for (ag, am), (bg, bm) in itertools.combinations_with_replacement(triple, 2):
    pairsums.add(((ag + bg) % gpp, (am + bm) % MOD2))

print('V,W=', V, W, 'nsteps=', nsteps, 'true_ord3=', true_ord3, 'setup', time.time() - t0)

def excluded_independent(t):
    need3 = t % MOD3
    ns = classes.get(need3)
    if not ns:
        return True
    n0 = ns[0]
    need_m2 = (-t) % MOD2
    tg = t % gpp
    x = pow(2, n0, gpp)
    for _ in range(nsteps):
        need_g = (x - tg) % gpp
        for (pg, pm) in triple:
            if ((need_g - pg) % gpp, (need_m2 - pm) % MOD2) in pairsums:
                return False
        x = (x * step) % gpp
    return True

exceptions = [-9743077, -7971607, -6908725, -6554431, -5845843, -5491549, -5137255, -4782961, -3720079, -3365785]
t0 = time.time()
for t in exceptions:
    print(t, 'excluded (independent replay):', excluded_independent(t))
print('test time', time.time() - t0)
