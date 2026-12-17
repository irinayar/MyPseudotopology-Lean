import Mathlib
import LeanCheck.PGSixPrimes

/-!
# PGseven, Proposition `prop:Ufailsmod7`: core number-theoretic fact

If an odd prime `p ≠ 7` divides a primitive value of `x^2 + xy + 2y^2` (that is, `gcd(x,y) = 1`),
then `p ≡ 1, 2` or `4 (mod 7)` (the quadratic residues modulo `7`). This is the key input to
`prop:Ufailsmod7`; the Chinese-remainder avoidance step and the pair family are not yet
formalized here.
-/

set_option autoImplicit false

namespace PG
namespace SevenUfailsMod7

open PG.PrimesSix

private theorem self_inverse_pow (n : ℕ) : ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n) = 1 := by
  rw [← pow_add, show n + n = 2 * n by ring, pow_mul]
  norm_num

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- `-7` is a square modulo `p` iff `p` is a square modulo `7`, for an odd prime `p ≠ 7`. -/
theorem legendreSym_neg_seven {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p (-7 : ℤ) = legendreSym 7 (p : ℤ) := by
  have hp : p.Prime := Fact.out
  have h1 : legendreSym p (-7 : ℤ) = legendreSym p (-1 : ℤ) * legendreSym p (7 : ℤ) := by
    have e : (-7 : ℤ) = (-1) * 7 := by ring
    rw [e]; exact legendreSym.mul p (-1) 7
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left hp2
  have h2 : legendreSym p (-1 : ℤ) = (-1 : ℤ) ^ (p / 2) := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_eq_neg_one_pow hodd]
  have h3 : legendreSym 7 (p : ℤ) = (-1 : ℤ) ^ (p / 2 * (7 / 2)) * legendreSym p (7 : ℤ) :=
    legendreSym.quadratic_reciprocity' hp2 (by norm_num)
  have hc := self_inverse_pow (p / 2 * (7 / 2))
  have h4 : legendreSym p (7 : ℤ) = (-1 : ℤ) ^ (p / 2 * (7 / 2)) * legendreSym 7 (p : ℤ) := by
    rw [h3, ← mul_assoc, hc, one_mul]
  rw [h1, h2, h4, ← mul_assoc, ← pow_add]
  have hexp : p / 2 + p / 2 * (7 / 2) = 2 * (2 * (p / 2)) := by ring
  rw [hexp, pow_mul]
  norm_num

/-- If an odd prime `p ≠ 7` divides `b ^ 2 + b * a + 2 * a ^ 2` with `p ∤ a`, then `p ≡ 1, 2` or
`4 (mod 7)`. -/
theorem one_two_four_mod_seven_of_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp7 : p ≠ 7)
    (a b : ℤ) (ha : ¬ (p : ℤ) ∣ a) (h : (p : ℤ) ∣ b ^ 2 + b * a + 2 * a ^ 2) :
    p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 := by
  have hfp : Fact p.Prime := ⟨hp⟩
  have h4 : (p : ℤ) ∣ (2 * b + a) ^ 2 + 7 * a ^ 2 := by
    have heq : (2 * b + a) ^ 2 + 7 * a ^ 2 = 4 * (b ^ 2 + b * a + 2 * a ^ 2) := by ring
    rw [heq]; exact Dvd.dvd.mul_left h 4
  have hsq := isSquare_of_dvd_sq_add hp a (2 * b + a) 7 ha h4
  have hne0 : ((7 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    apply hp7
    have hdvd : (p : ℤ) ∣ (7 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd 7 p).mp h0
    have hdvd' : p ∣ 7 := by exact_mod_cast hdvd
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdvd'
  have hne0' : ((-7 : ℤ) : ZMod p) ≠ 0 := by
    intro h0; apply hne0; have e : ((7:ℤ):ZMod p) = -((-7:ℤ):ZMod p) := by push_cast; ring
    rw [e, h0, neg_zero]
  have hsq' : IsSquare (((-7 : ℤ) : ZMod p)) := by
    have hcast : ((-7 : ℤ) : ZMod p) = -((7:ℤ) : ZMod p) := by push_cast; ring
    rw [hcast]; exact hsq
  have hleg1 : legendreSym p (-7 : ℤ) = 1 := (legendreSym.eq_one_iff p hne0').mpr hsq'
  have hleg2 : legendreSym 7 (p : ℤ) = 1 := by
    rw [← legendreSym_neg_seven hp2]; exact hleg1
  have hpne0 : ((p : ℤ) : ZMod 7) ≠ 0 := by
    intro h0
    apply hp7
    have h7dvd : (7 : ℤ) ∣ (p : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (p : ℤ) 7).mp h0
    have h7dvd' : (7 : ℕ) ∣ p := by exact_mod_cast h7dvd
    exact ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h7dvd').symm
  have hsqp : IsSquare (((p : ℤ) : ZMod 7)) := (legendreSym.eq_one_iff 7 hpne0).mp hleg2
  have hcast : ((p : ℤ) : ZMod 7) = ((p : ℕ) : ZMod 7) := by push_cast; ring
  rw [hcast] at hsqp hpne0
  have hmod : ((p : ℕ) : ZMod 7) = ((p % 7 : ℕ) : ZMod 7) := by
    conv_lhs => rw [← Nat.div_add_mod p 7]
    push_cast
    have h7 : (7 : ZMod 7) = 0 := by decide
    rw [h7]
    ring
  rw [hmod] at hsqp hpne0
  have hlt : p % 7 < 7 := Nat.mod_lt p (by norm_num)
  interval_cases (p % 7) <;>
    first
    | decide
    | exact absurd (by decide) hpne0
    | exact absurd hsqp (by decide)

end SevenUfailsMod7
end PG
