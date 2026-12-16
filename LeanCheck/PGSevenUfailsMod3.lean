import Mathlib

/-!
# PGseven, Proposition `prop:Ufailsmod3`: core number-theoretic fact

If a prime `p ≠ 3` divides a primitive value of `x^2 + xy + y^2` (that is, `gcd(x,y) = 1`), then
`p ≡ 1 (mod 3)`. This is the key input to `prop:Ufailsmod3`; the Chinese-remainder avoidance step
and the pair family (`n_b`, `n_b + 2`) are not yet formalized here.
-/

set_option autoImplicit false

namespace PG
namespace SevenUfailsMod3

/-- If a prime `p ≠ 3` divides `x ^ 2 + x * y + y ^ 2` with `p ∤ y`, then `p ≡ 1 (mod 3)`. -/
theorem one_mod_three_of_dvd_sq_add_mul_add_sq {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (x y : ℤ)
    (hy : ¬ (p : ℤ) ∣ y) (h : (p : ℤ) ∣ x ^ 2 + x * y + y ^ 2) : p % 3 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hy0 : (y : ZMod p) ≠ 0 := fun h0 => hy ((ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp h0)
  have h0 : ((x ^ 2 + x * y + y ^ 2 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  push_cast at h0
  set t : ZMod p := (x : ZMod p) * (y : ZMod p)⁻¹ with htdef
  have ht : t ^ 2 + t + 1 = 0 := by
    rw [htdef]
    field_simp
    linear_combination h0
  have ht3 : t ^ 3 = 1 := by
    have : t ^ 3 - 1 = (t - 1) * (t ^ 2 + t + 1) := by ring
    have h3 : t ^ 3 - 1 = 0 := by rw [this, ht, mul_zero]
    linear_combination h3
  have ht1 : t ≠ 1 := by
    intro h1
    rw [h1] at ht
    norm_num at ht
    have : (3 : ZMod p) = 0 := by linear_combination ht
    have h3dvd : (p : ℤ) ∣ 3 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (3 : ℤ) p).mp (by exact_mod_cast this)
      exact this
    have hp3' : (p : ℤ) = 3 := by
      have hp2 : (0:ℤ) < 3 := by norm_num
      have := Int.le_of_dvd hp2 h3dvd
      have hppos : (0:ℤ) < p := by exact_mod_cast hp.pos
      interval_cases (p : ℤ) <;> omega
    exact hp3 (by exact_mod_cast hp3')
  have ht0 : t ≠ 0 := by
    intro h0'
    rw [h0'] at ht3
    norm_num at ht3
  have htu : IsUnit t := isUnit_iff_ne_zero.mpr ht0
  set u : (ZMod p)ˣ := htu.unit with hudef
  have hu3 : u ^ 3 = 1 := by
    apply Units.ext
    push_cast [hudef]
    simpa using ht3
  have hu1 : u ≠ 1 := by
    intro h1
    apply ht1
    have := congrArg (Units.val) h1
    simpa [hudef] using this
  have hord3 : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
  have hordne1 : orderOf u ≠ 1 := fun h1 => hu1 (orderOf_eq_one_iff.mp h1)
  have hord : orderOf u = 3 := by
    have h3prime : Nat.Prime 3 := by norm_num
    rcases (Nat.dvd_prime h3prime).mp hord3 with h | h
    · exact absurd h hordne1
    · exact h
  have hcard : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [hord, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hcard
  have hp1 : 1 ≤ p := hp.one_le
  omega

end SevenUfailsMod3
end PG
