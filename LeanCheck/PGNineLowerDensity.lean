import Mathlib

/-!
# PGnine, Theorem `thm:lowerdensity`: the arithmetic steps

The sets `E_j` require `A j + A p ≤ v₂(z) ≤ C j + A p`, where `p` counts the auxiliary factors.
* `step_prime_aux`, `step_prime_one`, `step_aux`: the three updates of the proof of `R(E_j) ⊆ E_{j+1}`;
* `delta_bound`: `A Δ ≤ (C + A) j`;
* `lt_four_pow`: `l < 4^(l-1)` for `l ≥ 2`, which forces degree one;
* `odd_pow_sub_one`: `D^Δ - 1` is odd for even `D` and `Δ ≥ 1`.
-/

namespace PG
namespace NineLowerDensity

theorem step_prime_aux (A C v vD j p : ℕ) (h1 : A ≤ vD) (h2 : vD ≤ C)
    (hl : A * j + A * p ≤ v) (hu : v ≤ C * j + A * p) :
    A * (j + 1) + A * (p + 1) ≤ v + vD + A ∧ v + vD + A ≤ C * (j + 1) + A * (p + 1) := by
  simp only [Nat.mul_add, Nat.mul_one]
  omega

theorem step_prime_one (A C v vD j p : ℕ) (h1 : A ≤ vD) (h2 : vD ≤ C)
    (hl : A * j + A * p ≤ v) (hu : v ≤ C * j + A * p) :
    A * (j + 1) + A * p ≤ v + vD ∧ v + vD ≤ C * (j + 1) + A * p := by
  simp only [Nat.mul_add, Nat.mul_one]
  omega

theorem step_aux (A C v j p : ℕ) (hAC : A ≤ C) (hp : 1 ≤ p)
    (hl : A * j + A * p ≤ v) (hu : v ≤ C * j + A * p) :
    A * (j + 1) + A * (p - 1) ≤ v ∧ v ≤ C * (j + 1) + A * (p - 1) := by
  obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one] at *
  omega

theorem delta_bound (A C Δ v' j p : ℕ) (h1 : A * Δ ≤ v') (h2 : v' ≤ C * j + A * p) (hp : p ≤ j) :
    A * Δ ≤ (C + A) * j := by
  have : A * p ≤ A * j := Nat.mul_le_mul_left A hp
  rw [Nat.add_mul]
  omega

theorem lt_four_pow (l : ℕ) (hl : 2 ≤ l) : l < 4 ^ (l - 1) := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : 4 ^ (n + 1 - 1) = 4 * 4 ^ (n - 1) := by
      rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ]; ring
    omega

theorem odd_pow_sub_one (D : ℤ) (hD : Even D) (Δ : ℕ) (hΔ : 1 ≤ Δ) : Odd (D ^ Δ - 1) := by
  have h : Even (D ^ Δ) := hD.pow_of_ne_zero (by omega)
  obtain ⟨k, hk⟩ := h
  exact ⟨k - 1, by rw [hk]; ring⟩

end NineLowerDensity
end PG
