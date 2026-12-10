import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Prime.Basic

/-!
# TwoPrimesCollatz: the equation of the cycles with two odd elements

* `two_cycle_eq`: `2^a r = q s + ε` and `2^b s = q r + ε` give `2^a r² − 2^b s² = ε (r − s)`.
* `two_cycle_converse`: from `2^a r² − 2^b s² = ε (r − s)`, `s ≠ 0` and `s ∣ 2^a r − ε` one gets `q` with the two relations.
* `w`, `w_parity`, `w_strictMono`, `w_eq_two_pow`: the sequence `w₀ = 0, w₁ = 1, w_{m+2} = 6 w_{m+1} − w_m` (half the
  difference `x − y` of the solutions `x² − 2 y² = −1`, `1, 5, 29, …`): `w_{2n}` is divisible by `6` and `w_{2n+1}` is odd (`w_parity`), `w` is strictly
  increasing, and `w m = 2^j` only for `m = 1`, `j = 0`.

Not formalized: that all positive solutions of `x² − 2 y² = −1` are of this form, and the bounds on `N = (r − s)/2^a`.
No cited theorem is used.
-/

namespace TwoPrimesTwoCycleQ

theorem two_cycle_eq (q s r ε : ℤ) (a b : ℕ) (h1 : 2 ^ a * r = q * s + ε) (h2 : 2 ^ b * s = q * r + ε) :
    2 ^ a * r ^ 2 - 2 ^ b * s ^ 2 = ε * (r - s) := by
  linear_combination r * h1 - s * h2

theorem two_cycle_converse (s r ε : ℤ) (a b : ℕ) (hs : s ≠ 0)
    (hE : 2 ^ a * r ^ 2 - 2 ^ b * s ^ 2 = ε * (r - s)) (hd : s ∣ 2 ^ a * r - ε) :
    ∃ q : ℤ, 2 ^ a * r = q * s + ε ∧ 2 ^ b * s = q * r + ε := by
  obtain ⟨q, hq⟩ := hd
  refine ⟨q, by linarith, ?_⟩
  have h : s * (2 ^ b * s - ε) = s * (q * r) := by
    have e1 : s * (q * r) = r * (q * s) := by ring
    rw [e1]
    have e2 : q * s = 2 ^ a * r - ε := by linarith
    rw [e2]
    linear_combination (-1 : ℤ) * hE
  have := mul_left_cancel₀ hs h
  linarith

/-- `w 0 = 0, w 1 = 1, w (m+2) = 6 w (m+1) - w m`: `0, 1, 6, 35, 204, 1189, …`. -/
def w : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n + 2) => 6 * w (n + 1) - w n

theorem w_strictMono_step (n : ℕ) : 0 ≤ w n ∧ w n < w (n + 1) := by
  induction n with
  | zero => simp [w]
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    refine ⟨by linarith, ?_⟩
    have : w (n + 2) = 6 * w (n + 1) - w n := rfl
    rw [this]; linarith

theorem w_strictMono : StrictMono w := strictMono_nat_of_lt_succ (fun n => (w_strictMono_step n).2)

theorem w_parity (n : ℕ) : 6 ∣ w (2 * n) ∧ w (2 * n + 1) % 2 = 1 := by
  induction n with
  | zero => simp [w]
  | succ n ih =>
    obtain ⟨⟨k, hk⟩, ho⟩ := ih
    have e1 : w (2 * n + 2) = 6 * w (2 * n + 1) - w (2 * n) := rfl
    have e2 : w (2 * n + 3) = 6 * w (2 * n + 2) - w (2 * n + 1) := rfl
    have h6 : 6 ∣ w (2 * (n + 1)) := by
      have : 2 * (n + 1) = 2 * n + 2 := by ring
      rw [this, e1, hk]
      exact ⟨w (2 * n + 1) - k, by ring⟩
    refine ⟨h6, ?_⟩
    have : 2 * (n + 1) + 1 = 2 * n + 3 := by ring
    rw [this, e2]
    omega

theorem w_eq_two_pow (m j : ℕ) (h : w m = 2 ^ j) : m = 1 ∧ j = 0 := by
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · -- m = 2 n
    obtain ⟨⟨k, hk⟩, -⟩ := w_parity n
    rw [hk] at h
    have h3 : (3 : ℤ) ∣ 2 ^ j := ⟨2 * k, by rw [← h]; ring⟩
    have h3' : (3 : ℕ) ∣ 2 ^ j := by exact_mod_cast h3
    have h32 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3'
    norm_num at h32
  · -- m = 2 n + 1
    have ho := (w_parity n).2
    rw [h] at ho
    have hj : j = 0 := by
      by_contra hne
      have : (2 : ℤ) ^ j % 2 = 0 := by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
        simp [pow_succ]
      omega
    subst hj
    have h1 : w (2 * n + 1) = w 1 := by simpa [w] using h
    have := w_strictMono.injective h1
    omega

end TwoPrimesTwoCycleQ
