import Mathlib
import LeanCheck.PGSixPrimes
import LeanCheck.PGSevenNegQReciprocity

/-!
# PGseven, Proposition `prop:Ufailsmod43`: core number-theoretic fact

If an odd prime `p ≠ 43` divides a primitive value of `x^2 + xy + 11y^2` (that is,
`gcd(x,y) = 1`), then `p` is a quadratic residue modulo `43`. Unlike the `q = 7, 11, 19` cases,
the sign-cancellation step here is not re-derived: it is a direct instance of the general lemma
`PGSevenNegQReciprocity.legendreSym_neg_of_three_mod_four` (since `43 ≡ 3 (mod 4)`). The
Chinese-remainder avoidance step and the pair family are not yet formalized here.
-/

set_option autoImplicit false

namespace PG
namespace SevenUfailsMod43

open PG.PrimesSix
open PG.SevenNegQReciprocity

instance fact_prime_fortythree : Fact (Nat.Prime 43) := ⟨by norm_num⟩

/-- `-43` is a square modulo `p` iff `p` is a square modulo `43`, for an odd prime `p ≠ 43`;
a direct instance of the general lemma. -/
theorem legendreSym_neg_fortythree {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp43 : p ≠ 43) :
    legendreSym p (-43 : ℤ) = legendreSym 43 (p : ℤ) :=
  legendreSym_neg_of_three_mod_four hp2 (by norm_num) (by norm_num) hp43

/-- If an odd prime `p ≠ 43` divides `b ^ 2 + b * a + 11 * a ^ 2` with `p ∤ a`, then `p` is a
quadratic residue modulo `43`. -/
theorem qr_mod_fortythree_of_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp43 : p ≠ 43)
    (a b : ℤ) (ha : ¬ (p : ℤ) ∣ a) (h : (p : ℤ) ∣ b ^ 2 + b * a + 11 * a ^ 2) :
    IsSquare ((p : ZMod 43)) := by
  have hfp : Fact p.Prime := ⟨hp⟩
  have h4 : (p : ℤ) ∣ (2 * b + a) ^ 2 + 43 * a ^ 2 := by
    have heq : (2 * b + a) ^ 2 + 43 * a ^ 2 = 4 * (b ^ 2 + b * a + 11 * a ^ 2) := by ring
    rw [heq]; exact Dvd.dvd.mul_left h 4
  have hsq := isSquare_of_dvd_sq_add hp a (2 * b + a) 43 ha h4
  have hne0 : ((43 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    apply hp43
    have hdvd : (p : ℤ) ∣ (43 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd 43 p).mp h0
    have hdvd' : p ∣ 43 := by exact_mod_cast hdvd
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdvd'
  have hne0' : ((-43 : ℤ) : ZMod p) ≠ 0 := by
    intro h0; apply hne0; have e : ((43:ℤ):ZMod p) = -((-43:ℤ):ZMod p) := by push_cast; ring
    rw [e, h0, neg_zero]
  have hsq' : IsSquare (((-43 : ℤ) : ZMod p)) := by
    have hcast : ((-43 : ℤ) : ZMod p) = -((43:ℤ) : ZMod p) := by push_cast; ring
    rw [hcast]; exact hsq
  have hleg1 : legendreSym p (-43 : ℤ) = 1 := (legendreSym.eq_one_iff p hne0').mpr hsq'
  have hleg2 : legendreSym 43 (p : ℤ) = 1 := by
    rw [← legendreSym_neg_fortythree hp2 hp43]; exact hleg1
  have hpne0 : ((p : ℤ) : ZMod 43) ≠ 0 := by
    intro h0
    apply hp43
    have h43dvd : (43 : ℤ) ∣ (p : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (p : ℤ) 43).mp h0
    have h43dvd' : (43 : ℕ) ∣ p := by exact_mod_cast h43dvd
    exact ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h43dvd').symm
  have hsqp : IsSquare (((p : ℤ) : ZMod 43)) := (legendreSym.eq_one_iff 43 hpne0).mp hleg2
  have hcast : ((p : ℤ) : ZMod 43) = ((p : ℕ) : ZMod 43) := by push_cast; ring
  rwa [hcast] at hsqp

end SevenUfailsMod43
end PG
