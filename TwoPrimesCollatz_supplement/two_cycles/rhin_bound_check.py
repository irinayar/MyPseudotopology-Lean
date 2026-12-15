# Check of the sharper explicit bound for q=3 (T_3, U_3), after Rhin, quoted via Simons and de Weger,
# "Theoretical and computational bounds for m-cycles of the 3n+1-problem", version 1.44 (2010 update of
# Acta Arithmetica 117 (2005), 51-70), downloaded 15 December 2026 from
# https://math.deweger.net/papers/[35a]SidW-3n+1-v1.44[2010].pdf and read with pdftotext -layout.
#
# Their Section 5, Lemma 12 (after their Lemma 7, 8; "we apply the Proposition on p. 160 of Rhin [Rh]"):
# for a nontrivial m-cycle of the 3n+1 map with K odd numbers and L even numbers in total,
#   delta := (K+L) ln2 - K ln3  satisfies  delta > exp(-13.3*(ln(alpha) + ln K)),  alpha = ln3/ln2 = log_2(3).
# Since ln(alpha)+ln(K) = ln(alpha*K), this is delta > (alpha*K)^(-13.3).
# In our notation (K = A, K+L = L, for a T_3 cycle with A odd elements and L halvings): delta_+(A) > (alpha*A)^(-13.3).
#
# Independent check: ln(alpha) is computed here from scratch and compared with the paper's printed constant
# 0.46057 (read from the extracted text); this is the main numerical check available without re-deriving
# Rhin's own Proposition, which is not read here (quoted, not re-read, as throughout this article).
from decimal import Decimal, getcontext
getcontext().prec = 60

ln2 = Decimal(2).ln(); ln3 = Decimal(3).ln()
alpha = ln3/ln2
K13 = Decimal('13.3')

print('alpha = ln3/ln2        = %.10f' % alpha)
print('ln(alpha)              = %.10f   (paper prints 0.46057)' % alpha.ln())
assert abs(alpha.ln() - Decimal('0.46057')) < Decimal('0.0001')
print('check: matches to 4 decimal places (SdW print 0.46057, one unit above the true 0.46056) -- PASS')
print()

def rhin_lower_bound_ln_delta(A):
    return -K13*(alpha.ln() + Decimal(A).ln())

# Cycle-bound coefficient: m <= A/(3*delta_+(A)) < A/3 * (alpha*A)^13.3 = (alpha^13.3/3) * A^14.3
# The Theorem as stated in the article uses SdW's LITERAL printed constant 0.46057, not the exact ln(alpha),
# since ln(alpha)=0.460561 rounds to 0.46056, one unit below the printed 0.46057 (checked above): using the
# exact value would be a marginally stronger, unverified-from-the-printed-text claim. So the coefficient is
# exp(13.3*0.46057)/3, not alpha^13.3/3 (the two differ in the 4th significant figure).
base = (K13*Decimal('0.46057')).exp()/3
print('exp(13.3*0.46057) / 3   = %.6f  (T_3 coefficient, before rounding up; literal SdW constant)' % base)
print('alpha^13.3 / 3          = %.6f  (for comparison only, not used in the article''s Theorem)' % ((K13*alpha.ln()).exp()/3))
C_T3 = Decimal('152.48')
C_U3 = Decimal('152.81')
E = Decimal('14.3')
ok = True
for A in (1, 2, 3, 10, 1000, 10**6):
    lhs_T = base*Decimal(A)**E
    rhs_T = C_T3*Decimal(A)**E
    lhs_U = base*Decimal(A)**E + Decimal(1)/3
    rhs_U = C_U3*Decimal(A)**E
    if lhs_T > rhs_T or lhs_U > rhs_U:
        ok = False
        print('VIOLATION at A=', A)
print('rounded-up coefficients 152.48 (T_3), 152.81 (U_3) checked for A in {1,2,3,10,1000,10^6}:', 'PASS' if ok else 'FAIL')
print()

# Comparison with the exact computed value at A = q_1999 (reconstructed independently last night; reused here
# as a constant, since reconstructing it again costs a few minutes for no new information).
lnA_q1999 = Decimal('2374.147356855637')
exact_lb = Decimal('-2382.618492183648')      # ln(delta_+) >= this, from c_+ = 2.09427e-4 / q_1999
lmn95_lb = Decimal('-104579032.039880')       # ln(delta_+) >= this, from last night's generic Theorem (q general)
rhin_lb = -K13*(alpha.ln() + lnA_q1999)
print('At A = q_1999 (1032 digits):')
print('  exact computed lower bound on ln(delta_+)     = %.3f' % exact_lb)
print('  Rhin-based lower bound on ln(delta_+)         = %.3f' % rhin_lb)
print('  last night''s generic (any q) lower bound      = %.3f' % lmn95_lb)
print('  Rhin is weaker than exact by a factor (in the exponent) of %.2f' % (rhin_lb/exact_lb))
print('  Rhin improves on the generic bound by a factor (in the exponent) of %.1f' % (lmn95_lb/rhin_lb))
print()

# Sanity check at the known valid range K > 9.024e8 (Crandall's Corollary 2 in the same paper): the resulting
# cycle bound should not be absurdly small (it will still be astronomically large, but that is expected).
K = Decimal('9.024e8')
bound = C_T3*K**E
log10bound = +(bound.ln()/Decimal(10).ln())
print("Sanity at K = 9.024e8 (a value known, by Crandall's lemma, to be a valid lower bound on K for any")
print('nontrivial cycle): the resulting upper bound on the least element is about 10^%.1f (a large but finite' % log10bound)
print('number, consistent with -- not contradicting -- the known exact lower bound xmin > 5.7646e18).')

