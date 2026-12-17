# Check of the elementary floor/ceiling derivation of Theorem thm:rhin from the reconstructed raw
# two-logarithm estimate (Lemma lem:rhinraw), added 17 December 2026 after a ChatGPT pre-publication
# audit found the article's previous proof of the extension to delta_-(A) (the U_3 / floor case) rested
# on an unverified, cycle-specific assumption (that Simons-de Weger's Lemma 8, derived only for actual
# T_3 cycles, "carries over unchanged" to U_3). This script verifies the new proof's arithmetic:
#   raw estimate: |u ln2 + v ln3| > H^(-13.3), H = max(|u|,|v|) >= 2, for all integers u, v not both 0
#   (reconstructed from SdW's own derivation of their Lemma 12, not read directly in Rhin's paper --
#   see the article's Lemma lem:rhinraw for the reconstruction argument).
#   c := exp(0.46057) (SdW's literal printed constant), alpha := log_2(3) = ln3/ln2.
#   Floor case A=1: checked directly (L_-=1=H, excluded from the Lemma -- see counterexamples below).
#   Floor case A>=2: L_- = floor(A*alpha) >= A+1 >= 3, and L_- < A*c; Lemma applies validly.
#   Ceiling case A>=2: either L_+ <= A*c (same argument, L_+>=3 always), or L_+ > A*c, giving
#     delta_+(A) > A*c*ln2 - A*ln3 = A*ln2*(c-alpha) > 1e-5*A, which exceeds (A*c)^(-13.3) for A >= 2.
#   Ceiling case A=1: checked directly (L_+ = 2); also independently confirmed by the article's
#   existing Proposition prop:rhin-tight (the conservative continued-fraction bound), already checked
#   over the first 10000 convergents by rhin_bound_tightness.py.
#
# Second repair (same day, caught by an independent referee agent): the Lemma as first drafted had no
# lower threshold on H and is literally FALSE at H=1 -- see the counterexamples checked below. The
# Lemma is now restricted to H>=2 (costing nothing, since SdW's own cycle variables give H=K+L>=2
# always), and the floor case at A=1 (where H=1) is checked directly instead, exactly mirroring the
# ceiling case's existing A=1 treatment.
from decimal import Decimal, getcontext
getcontext().prec = 60

ln2 = Decimal(2).ln(); ln3 = Decimal(3).ln()
alpha = ln3/ln2
c = Decimal('0.46057').exp()
K13 = Decimal('13.3')

print('alpha = log_2(3)        = %.10f' % alpha)
print('c = exp(0.46057)        = %.10f' % c)
print('c - alpha               = %.10e   (must be > 0)' % (c-alpha))
assert c > alpha
print('(c-alpha)*ln2           = %.10e   (must exceed 1e-5)' % ((c-alpha)*ln2))
assert (c-alpha)*ln2 > Decimal('1e-5')
print()

def target_exact(A):
    # (A*c)^(-13.3) computed via logs, matching e^{-13.3(0.46057+lnA)} exactly
    return (-K13*(Decimal('0.46057')+Decimal(A).ln())).exp()

bridge_const = (c-alpha)*ln2
print('Checking the ceiling bridge bound (c-alpha)*ln2*A > (A*c)^(-13.3) for A = 2..20 and A = 1000:')
ok = True
for A in list(range(2,21)) + [1000, 10**6]:
    A = Decimal(A)
    lhs = bridge_const*A
    rhs = target_exact(A)
    passed = lhs > rhs
    ok = ok and passed
    if A <= 5 or not passed:
        print('  A=%s: bridge=%.6e  target=%.6e  bridge/target=%.3f  %s' %
              (A, lhs, rhs, lhs/rhs, 'PASS' if passed else 'FAIL'))
print('ceiling bridge bound for A>=2:', 'PASS (checked A=2..20,1000,1e6; monotone in A beyond)' if ok else 'FAIL')
print()

print('Direct check at A=1 (both floor and ceiling, exact convergents L_-=1, L_+=2):')
A1 = Decimal(1)
delta_minus_1 = A1*ln3 - Decimal(1)*ln2
delta_plus_1  = Decimal(2)*ln2 - A1*ln3
t1 = target_exact(A1)
print('  delta_-(1) = %.10f, target = %.10e, ratio = %.3f  %s' %
      (delta_minus_1, t1, delta_minus_1/t1, 'PASS' if delta_minus_1 > t1 else 'FAIL'))
print('  delta_+(1) = %.10f, target = %.10e, ratio = %.3f  %s' %
      (delta_plus_1, t1, delta_plus_1/t1, 'PASS' if delta_plus_1 > t1 else 'FAIL'))
print('  (note: at A=1, L_+=2 > A*c, so the ceiling bridge sub-case fails here --')
print('   this A=1 case is handled by direct computation above, not by the bridge.)')
print()

print('Floor case general check (L_- = floor(A*alpha) < A*c for A up to 10^6, spot check):')
ok2 = True
for A in [1,2,3,5,10,100,10**6]:
    Ad = Decimal(A)
    Lminus = int(Ad*alpha)
    if Lminus > Ad*c:
        ok2 = False
        print('  VIOLATION at A=', A)
print('floor L_- < A*c for all spot-checked A:', 'PASS' if ok2 else 'FAIL')
print()

print('Floor case: L_- == A only at A=1, so L_- >= A+1 >= 3 (H>=2, Lemma applies) for A>=2:')
ok3 = True
for A in range(1, 11):
    Ad = Decimal(A)
    Lminus = int(Ad*alpha)
    eq = (Lminus == A)
    if (A == 1) != eq:
        ok3 = False
    print('  A=%d: L_-=%d, L_-==A? %s' % (A, Lminus, eq))
print('L_-==A iff A==1, for A=1..10:', 'PASS' if ok3 else 'FAIL')
print()

print('Counterexamples showing Lemma rhinraw is FALSE without the H>=2 restriction (found by an')
print('independent referee agent, 17 December 2026):')
for (u, v, label) in [(-1, 1, '(-1,1), H=1'), (1, 0, '(1,0), H=1')]:
    lhs = abs(u*ln2 + v*ln3)
    H = max(abs(u), abs(v))
    rhs = Decimal(H)**Decimal('-13.3')
    print('  (u,v)=%s: |u*ln2+v*ln3| = %.10f, H^-13.3 = %.10f, lemma claim holds? %s (must be False)' %
          (label, lhs, rhs, lhs > rhs))
    assert not (lhs > rhs), 'counterexample unexpectedly satisfies the unrestricted Lemma'
print('Both counterexamples confirmed -- the unrestricted Lemma (no H>=2 floor) is false. PASS')
