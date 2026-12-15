# Numerical sanity check of the LMN95 corollary (quoted from J.-H. Evertse, "Linear forms in logarithms", Leiden lecture notes,
# chapter 5, Exercise 5.1, extracted by pdftotext from the primary-adjacent source, 14 Dec 2026):
#
# For positive rationals a1, a2 != 1, non-zero integers b1, b2, Lambda := b1*ln(a1) - b2*ln(a2) != 0:
#   ln|Lambda| >= -24.34 * ( max{ ln( |b1|/lnH(a2) + |b2|/lnH(a1) ) + 0.14 , 21 } )^2 * lnH(a1) * lnH(a2)
# with H(x/y) = max(|x|,|y|) for x/y in lowest terms.
#
# Applied here with a1=2 (H=2), a2=q (H=q, q an odd integer >= 3), b1=L, b2=A.
# This script: (1) checks the bound is never violated on a large, varied set of (q,L,A), using exact high-precision
# logarithms (mpmath-free: Decimal with enough digits); (2) evaluates the resulting cycle-length bound m < (A/q)*exp(g(q,A))
# at a few sizes, to see it is a genuine (if very weak) finite, correctly-signed bound.
from decimal import Decimal, getcontext
import random
getcontext().prec=80

def ln(x): return Decimal(x).ln()

def g(q, L, A):
    # returns the RHS magnitude: -ln|Lambda| upper bound estimate g(q,A) >= -ln|Lambda| is WRONG framing;
    # we want: ln|Lambda| >= -g  i.e.  g = 24.34 * (max{...})^2 * ln2 * lnq
    ln2 = ln(2); lnq = ln(q)
    inner = (Decimal(L)/lnq + Decimal(A)/ln2)
    term = inner.ln() + Decimal('0.14')
    M = max(term, Decimal(21))
    return Decimal('24.34') * M*M * ln2 * lnq

def true_log_abs_lambda(q, L, A):
    return abs(Decimal(L)*ln(2) - Decimal(A)*ln(q))

random.seed(1)
bad = 0
tests = 0
worst_margin = None
for _ in range(4000):
    q = random.choice([3,5,7,9,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,127,181,199,997,2003])
    A = random.randint(1, 2000)
    L = random.choice([ (Decimal(A)*ln(q)/ln(2)).to_integral_value(rounding='ROUND_CEILING'),
                         (Decimal(A)*ln(q)/ln(2)).to_integral_value(rounding='ROUND_FLOOR'),
                         random.randint(1, 4*A) ])
    L = int(L)
    if L == 0: continue
    tgt = true_log_abs_lambda(q, L, A)
    if tgt == 0: continue  # L ln2 = A ln q impossible for integers but guard anyway
    bound = -g(q, L, A)   # claimed: ln|Lambda| >= bound
    tests += 1
    margin = tgt - bound  # should be >= 0 (true value log is >= the claimed lower bound)
    if margin < 0:
        bad += 1
        print('VIOLATION', q, L, A, 'true ln|Lambda|=', +tgt, 'claimed lower bound=', +bound)
    if worst_margin is None or margin < worst_margin[0]:
        worst_margin = (margin, q, L, A)

print('tests', tests, 'violations', bad)
print('closest case (smallest true-minus-bound margin):', worst_margin[1:], 'margin', +worst_margin[0])

# Now evaluate the cycle-length consequence at a few explicit sizes, with the SPECIFIC L = ceil(A*log2(q)) as in the article's
# delta_+(A) (positive gap), for q=3 (3x+1) and a general q, at small, medium, large A, to see the shape of the bound.
print()
print('Cycle-length consequence  m < (A/q) * exp(g(q,A))  with L = ceil(A log2 q):')
for q in (3, 5, 11, 999):
    for A in (5, 20, 100, 665, 1000, 10000):
        L = int((Decimal(A)*ln(q)/ln(2)).to_integral_value(rounding='ROUND_CEILING'))
        gg = g(q, L, A)
        # report log10 of the bound on m, since the bound itself is astronomically large
        log10_bound_on_m = (ln(A) - ln(q) + gg) / ln(10)
        print('q=%4d A=%6d L=%8d  g(q,A)=%12.3f   log10(bound on m) ~ %.3e' % (q, A, L, +gg, +log10_bound_on_m))

# ---------------------------------------------------------------------------------------------------------------
# Remark rem:weak of TwoPrimesCollatzII: the comparison at A = q_1999 (exact, not an approximate ln(A)).
# An earlier draft of this remark used ln(A) ~ 1032*ln(10) as a stand-in for ln(q_1999); this understated ln(A)
# by about 2.7 (true ln(q_1999) = 2374.147..., not 1032*ln(10) = 2376.8...), which by itself is a small error, but
# the SAME imprecision, propagated into the much larger quantity g(q,A) (which depends on ln(A) inside a squared
# logarithm), changed g by about 1.58x. This section recomputes everything from the exact integer q_1999.
import sys
sys.set_int_max_str_digits(0)
getcontext().prec = 2500+100
def continued_fraction_convergents(alpha, nterms, ndig):
    num = int(alpha*Decimal(10)**ndig); den = 10**ndig
    x_n, x_d = num, den
    p_prev, q_prev, p, q = 0, 1, 1, 0
    conv = []
    for i in range(nterms):
        c = x_n//x_d
        p_prev, p = p, c*p+p_prev
        q_prev, q = q, c*q+q_prev
        conv.append((p, q))
        x_n, x_d = x_d, x_n - c*x_d
        if x_d == 0: break
    return conv

ln2_hp = ln(2); ln3_hp = ln(3)
alpha = ln3_hp/ln2_hp
conv2000 = continued_fraction_convergents(alpha, 2001, 2500)
p1999, q1999 = conv2000[1999]
print()
print('Remark rem:weak, exact recomputation at A = q_1999:')
print('  digits of q_1999:', len(str(q1999)))
lnA = ln(q1999)
print('  ln(q_1999)        = %.6f' % lnA)
c_plus = Decimal('2.09427e-4')
lb = c_plus.ln() - lnA
print('  ln(delta_+) lower bound (exact A) = %.6f' % lb)
L = (Decimal(q1999)*ln3_hp/ln2_hp).to_integral_value(rounding='ROUND_CEILING')
gg = g(3, L, q1999)
print('  g(3, L, q_1999)   = %.6f' % gg)
print('  ratio g / |lower bound| = %.6f' % (gg/(-lb)))
