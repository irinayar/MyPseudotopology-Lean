import Mathlib
import LeanCheck.PGSixPrimes

/-!
# PGseven, Proposition `prop:Ufailsmod19`: core number-theoretic fact

If an odd prime `p ≠ 19` divides a primitive value of `x^2 + xy + 5y^2` (that is, `gcd(x,y) = 1`),
then `p` is a quadratic residue modulo `19`. This is the key input to `prop:Ufailsmod19`; the
Chinese-remainder avoidance step and the pair family are not yet formalized here.
-/

set_option autoImplicit false

namespace PG
namespace SevenUfailsMod19

open PG.PrimesSix

private theorem self_inverse_pow (n : ℕ) : ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n) = 1 := by
  rw [← pow_add, show n + n = 2 * n by ring, pow_mul]
  norm_num

instance fact_prime_nineteen : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- `-19` is a square modulo `p` iff `p` is a square modulo `19`, for an odd prime `p ≠ 19`. -/
theorem legendreSym_neg_nineteen {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p (-19 : ℤ) = legendreSym 19 (p : ℤ) := by
  have hp : p.Prime := Fact.out
  have h1 : legendreSym p (-19 : ℤ) = legendreSym p (-1 : ℤ) * legendreSym p (19 : ℤ) := by
    have e : (-19 : ℤ) = (-1) * 19 := by ring
    rw [e]; exact legendreSym.mul p (-1) 19
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left hp2
  have h2 : legendreSym p (-1 : ℤ) = (-1 : ℤ) ^ (p / 2) := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_eq_neg_one_pow hodd]
  have h3 : legendreSym 19 (p : ℤ) = (-1 : ℤ) ^ (p / 2 * (19 / 2)) * legendreSym p (19 : ℤ) :=
    legendreSym.quadratic_reciprocity' hp2 (by norm_num)
  have hc := self_inverse_pow (p / 2 * (19 / 2))
  have h4 : legendreSym p (19 : ℤ) = (-1 : ℤ) ^ (p / 2 * (19 / 2)) * legendreSym 19 (p : ℤ) := by
    rw [h3, ← mul_assoc, hc, one_mul]
  rw [h1, h2, h4, ← mul_assoc, ← pow_add]
  have hexp : p / 2 + p / 2 * (19 / 2) = 2 * (5 * (p / 2)) := by ring
  rw [hexp, pow_mul]
  norm_num

/-- If an odd prime `p ≠ 19` divides `b ^ 2 + b * a + 5 * a ^ 2` with `p ∤ a`, then `p` is a
quadratic residue modulo `19`. -/
theorem qr_mod_nineteen_of_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp19 : p ≠ 19)
    (a b : ℤ) (ha : ¬ (p : ℤ) ∣ a) (h : (p : ℤ) ∣ b ^ 2 + b * a + 5 * a ^ 2) :
    p % 19 = 1 ∨ p % 19 = 4 ∨ p % 19 = 5 ∨ p % 19 = 6 ∨ p % 19 = 7 ∨ p % 19 = 9 ∨
      p % 19 = 11 ∨ p % 19 = 16 ∨ p % 19 = 17 := by
  have hfp : Fact p.Prime := ⟨hp⟩
  have h4 : (p : ℤ) ∣ (2 * b + a) ^ 2 + 19 * a ^ 2 := by
    have heq : (2 * b + a) ^ 2 + 19 * a ^ 2 = 4 * (b ^ 2 + b * a + 5 * a ^ 2) := by ring
    rw [heq]; exact Dvd.dvd.mul_left h 4
  have hsq := isSquare_of_dvd_sq_add hp a (2 * b + a) 19 ha h4
  have hne0 : ((19 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    apply hp19
    have hdvd : (p : ℤ) ∣ (19 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd 19 p).mp h0
    have hdvd' : p ∣ 19 := by exact_mod_cast hdvd
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdvd'
  have hne0' : ((-19 : ℤ) : ZMod p) ≠ 0 := by
    intro h0; apply hne0; have e : ((19:ℤ):ZMod p) = -((-19:ℤ):ZMod p) := by push_cast; ring
    rw [e, h0, neg_zero]
  have hsq' : IsSquare (((-19 : ℤ) : ZMod p)) := by
    have hcast : ((-19 : ℤ) : ZMod p) = -((19:ℤ) : ZMod p) := by push_cast; ring
    rw [hcast]; exact hsq
  have hleg1 : legendreSym p (-19 : ℤ) = 1 := (legendreSym.eq_one_iff p hne0').mpr hsq'
  have hleg2 : legendreSym 19 (p : ℤ) = 1 := by
    rw [← legendreSym_neg_nineteen hp2]; exact hleg1
  have hpne0 : ((p : ℤ) : ZMod 19) ≠ 0 := by
    intro h0
    apply hp19
    have h19dvd : (19 : ℤ) ∣ (p : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (p : ℤ) 19).mp h0
    have h19dvd' : (19 : ℕ) ∣ p := by exact_mod_cast h19dvd
    exact ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h19dvd').symm
  have hsqp : IsSquare (((p : ℤ) : ZMod 19)) := (legendreSym.eq_one_iff 19 hpne0).mp hleg2
  have hcast : ((p : ℤ) : ZMod 19) = ((p : ℕ) : ZMod 19) := by push_cast; ring
  rw [hcast] at hsqp hpne0
  have hmod : ((p : ℕ) : ZMod 19) = ((p % 19 : ℕ) : ZMod 19) := by
    conv_lhs => rw [← Nat.div_add_mod p 19]
    push_cast
    have h19 : (19 : ZMod 19) = 0 := by decide
    rw [h19]
    ring
  rw [hmod] at hsqp hpne0
  have hlt : p % 19 < 19 := Nat.mod_lt p (by norm_num)
  interval_cases (p % 19) <;>
    first
    | decide
    | exact absurd (by decide) hpne0
    | exact absurd hsqp (by decide)

end SevenUfailsMod19
end PG
