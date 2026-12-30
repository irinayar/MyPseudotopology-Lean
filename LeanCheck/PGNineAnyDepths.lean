import Mathlib

/-!
# PGnine, Theorem `thm:anydepths`: the arithmetic of growing intercepts

With intercepts `u_{b,i} = 1 + q(b+i)` and multipliers `D ≥ 4`:
* the gap `D^Δ u_k - u_i` of two auxiliary points is at least `3 u_k` (`gap_ge`);
* consecutive root magnitudes have ratio at least `4` (`ratio_ge`);
* every intercept is `≡ 1 (mod q)` and the intercepts increase with `i`.
-/

namespace PG
namespace NineAnyDepths

theorem pow_ge_four {D Δ : ℕ} (hD : 4 ≤ D) (hΔ : 1 ≤ Δ) : 4 ≤ D ^ Δ :=
  le_trans hD (Nat.le_self_pow (by omega) D)

theorem gap_ge {D Δ u v : ℕ} (hD : 4 ≤ D) (hΔ : 1 ≤ Δ) (hvu : v ≤ u) :
    3 * u ≤ D ^ Δ * u - v := by
  have h := Nat.mul_le_mul_right u (pow_ge_four hD hΔ)
  omega

theorem ratio_ge {D e u v : ℕ} (hD : 4 ≤ D) (he : 1 ≤ e) (hvu : v ≤ u) :
    4 * v ≤ u * D ^ e := by
  have h := Nat.mul_le_mul_right u (pow_ge_four hD he)
  nlinarith

theorem intercept_mod (q b i : ℕ) (hq : 2 ≤ q) : (1 + q * (b + i)) % q = 1 := by
  rw [Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

theorem intercept_strictMono (q b : ℕ) (hq : 1 ≤ q) :
    StrictMono (fun i : ℕ => 1 + q * (b + i)) := by
  intro i k hik
  have : q * (b + i) < q * (b + k) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  simp only
  omega

end NineAnyDepths
end PG
