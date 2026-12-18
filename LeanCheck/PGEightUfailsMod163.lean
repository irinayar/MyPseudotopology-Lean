import Mathlib
import LeanCheck.PGSixPrimes
import LeanCheck.PGSevenNegQReciprocity

/-!
# PGeight, Proposition `prop:Ufailsmod163`: core number-theoretic fact

If an odd prime `p ≠ 163` divides a primitive value of `x^2 + xy + 41y^2` (that is,
`gcd(x,y) = 1`), then `p` is a quadratic residue modulo `163`. As for the `q = 67` case, the
sign-cancellation step is not re-derived: it is a direct instance of the general lemma
`PGSevenNegQReciprocity.legendreSym_neg_of_three_mod_four` (since `163 ≡ 3 (mod 4)`). The
Chinese-remainder avoidance step and the pair family are not formalized here.
-/

set_option autoImplicit false

namespace PG
namespace EightUfailsMod163

open PG.PrimesSix
open PG.SevenNegQReciprocity

instance fact_prime_onesixtythree : Fact (Nat.Prime 163) := ⟨by norm_num⟩

/-- `-163` is a square modulo `p` iff `p` is a square modulo `163`, for an odd prime `p ≠ 163`;
a direct instance of the general lemma. -/
theorem legendreSym_neg_onesixtythree {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp163 : p ≠ 163) :
    legendreSym p (-163 : ℤ) = legendreSym 163 (p : ℤ) :=
  legendreSym_neg_of_three_mod_four hp2 (by norm_num) (by norm_num) hp163

/-- If an odd prime `p ≠ 163` divides `b ^ 2 + b * a + 41 * a ^ 2` with `p ∤ a`, then `p` is a
quadratic residue modulo `163`. -/
theorem qr_mod_onesixtythree_of_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp163 : p ≠ 163)
    (a b : ℤ) (ha : ¬ (p : ℤ) ∣ a) (h : (p : ℤ) ∣ b ^ 2 + b * a + 41 * a ^ 2) :
    IsSquare ((p : ZMod 163)) := by
  have hfp : Fact p.Prime := ⟨hp⟩
  have h4 : (p : ℤ) ∣ (2 * b + a) ^ 2 + 163 * a ^ 2 := by
    have heq : (2 * b + a) ^ 2 + 163 * a ^ 2 = 4 * (b ^ 2 + b * a + 41 * a ^ 2) := by ring
    rw [heq]; exact Dvd.dvd.mul_left h 4
  have hsq := isSquare_of_dvd_sq_add hp a (2 * b + a) 163 ha h4
  have hne0 : ((163 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    apply hp163
    have hdvd : (p : ℤ) ∣ (163 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd 163 p).mp h0
    have hdvd' : p ∣ 163 := by exact_mod_cast hdvd
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdvd'
  have hne0' : ((-163 : ℤ) : ZMod p) ≠ 0 := by
    intro h0; apply hne0; have e : ((163:ℤ):ZMod p) = -((-163:ℤ):ZMod p) := by push_cast; ring
    rw [e, h0, neg_zero]
  have hsq' : IsSquare (((-163 : ℤ) : ZMod p)) := by
    have hcast : ((-163 : ℤ) : ZMod p) = -((163:ℤ) : ZMod p) := by push_cast; ring
    rw [hcast]; exact hsq
  have hleg1 : legendreSym p (-163 : ℤ) = 1 := (legendreSym.eq_one_iff p hne0').mpr hsq'
  have hleg2 : legendreSym 163 (p : ℤ) = 1 := by
    rw [← legendreSym_neg_onesixtythree hp2 hp163]; exact hleg1
  have hpne0 : ((p : ℤ) : ZMod 163) ≠ 0 := by
    intro h0
    apply hp163
    have h163dvd : (163 : ℤ) ∣ (p : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (p : ℤ) 163).mp h0
    have h163dvd' : (163 : ℕ) ∣ p := by exact_mod_cast h163dvd
    exact ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h163dvd').symm
  have hsqp : IsSquare (((p : ℤ) : ZMod 163)) := (legendreSym.eq_one_iff 163 hpne0).mp hleg2
  have hcast : ((p : ℤ) : ZMod 163) = ((p : ℕ) : ZMod 163) := by push_cast; ring
  rwa [hcast] at hsqp

end EightUfailsMod163
end PG
