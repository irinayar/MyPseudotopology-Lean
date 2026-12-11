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
* `fixed_point_T`, `fixed_point_U`: a cycle with one odd element is `n = 1` with `q + 1 = 2^v` (`T_q`) resp. `q = 2^v + 1` (`U_q`).
* `d_mul_s`, `d_mul_r`, `d_dvd`, `d_odd`, `d_mul_N`: with `d = ε(2^(a+b) − q²)`: `d s = q + 2^a`, `d r = q + 2^b`, `d ∣ 2^a (2^c − 1)` for `b = a + c`, and `d` is odd for odd `q`, `a ≥ 1`
  (the divisibility `d ∣ 2^c − 1` follows); and `d |N| = 2^c − 1` for `r − s = ε 2^a N` (`d_mul_N`). The theorems of Beukers and Nagell are not formalized.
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

/-- With `d = ε (2^(a+b) − q²)`: `d s = q + 2^a` and `d r = q + 2^b` (ε = ±1). -/
theorem d_mul_s (q s r ε : ℤ) (a b : ℕ) (hε : ε * ε = 1) (h1 : 2 ^ a * r = q * s + ε) (h2 : 2 ^ b * s = q * r + ε) :
    (ε * (2 ^ (a + b) - q ^ 2)) * s = q + 2 ^ a := by
  have e : (2 : ℤ) ^ (a + b) = 2 ^ a * 2 ^ b := pow_add 2 a b
  rw [e]
  linear_combination (ε * 2 ^ a) * h2 + (ε * q) * h1 + (q + 2 ^ a) * hε

theorem d_mul_r (q s r ε : ℤ) (a b : ℕ) (hε : ε * ε = 1) (h1 : 2 ^ a * r = q * s + ε) (h2 : 2 ^ b * s = q * r + ε) :
    (ε * (2 ^ (a + b) - q ^ 2)) * r = q + 2 ^ b := by
  have e : (2 : ℤ) ^ (a + b) = 2 ^ a * 2 ^ b := pow_add 2 a b
  rw [e]
  linear_combination (ε * 2 ^ b) * h1 + (ε * q) * h2 + (q + 2 ^ b) * hε

/-- `d ∣ 2^a (2^c − 1)` where `b = a + c`. -/
theorem d_dvd (q s r ε : ℤ) (a c : ℕ) (hε : ε * ε = 1) (h1 : 2 ^ a * r = q * s + ε) (h2 : 2 ^ (a + c) * s = q * r + ε) :
    (ε * (2 ^ (a + (a + c)) - q ^ 2)) ∣ 2 ^ a * (2 ^ c - 1) := by
  have hs := d_mul_s q s r ε a (a + c) hε h1 h2
  have hr := d_mul_r q s r ε a (a + c) hε h1 h2
  refine ⟨r - s, ?_⟩
  have : (2 : ℤ) ^ (a + c) = 2 ^ a * 2 ^ c := pow_add 2 a c
  linear_combination hs - hr - this

/-- `d` is odd when `q` is odd and `a ≥ 1`. -/
theorem d_odd (q s r ε : ℤ) (a b : ℕ) (ha : 1 ≤ a) (hq : q % 2 = 1) (hε : ε * ε = 1)
    (h1 : 2 ^ a * r = q * s + ε) (h2 : 2 ^ b * s = q * r + ε) :
    (ε * (2 ^ (a + b) - q ^ 2)) % 2 = 1 := by
  have h := d_mul_s q s r ε a b hε h1 h2
  have h2a : (2 : ℤ) ^ a % 2 = 0 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' ha
    simp [pow_succ]
  have hodd : (q + 2 ^ a) % 2 = 1 := by omega
  rw [← h] at hodd
  rcases Int.emod_two_eq_zero_or_one (ε * (2 ^ (a + b) - q ^ 2)) with h0 | h0
  · have : (ε * (2 ^ (a + b) - q ^ 2) * s) % 2 = 0 := by simp [Int.mul_emod, h0]
    omega
  · exact h0

/-- `d (r − s) = 2^a (2^c − 1)`, and if `r − s = ε 2^a N` then `d · (ε N) = 2^c − 1`, that is `d |N| = 2^c − 1`. -/
theorem d_mul_N (q s r ε N : ℤ) (a c : ℕ) (hε : ε * ε = 1) (h1 : 2 ^ a * r = q * s + ε) (h2 : 2 ^ (a + c) * s = q * r + ε)
    (hN : r - s = ε * 2 ^ a * N) :
    (ε * (2 ^ (a + (a + c)) - q ^ 2)) * (ε * N) = 2 ^ c - 1 := by
  have hs := d_mul_s q s r ε a (a + c) hε h1 h2
  have hr := d_mul_r q s r ε a (a + c) hε h1 h2
  have e : (2 : ℤ) ^ (a + c) = 2 ^ a * 2 ^ c := pow_add 2 a c
  have key : (ε * (2 ^ (a + (a + c)) - q ^ 2)) * (r - s) = 2 ^ a * (2 ^ c - 1) := by
    linear_combination hr - hs - e
  rw [hN] at key
  have h2a : (2 : ℤ) ^ a ≠ 0 := pow_ne_zero a (by norm_num)
  apply mul_left_cancel₀ h2a
  linear_combination key

/-- One odd element: `T_q(n) = n` means `q n + 1 = 2^v n`; then `n = 1` and `q + 1 = 2^v`. -/
theorem fixed_point_T (n q v : ℕ) (hn : 0 < n) (h : q * n + 1 = 2 ^ v * n) : n = 1 ∧ q + 1 = 2 ^ v := by
  have h1 : (n : ℤ) * (2 ^ v - q) = 1 := by
    have : ((q * n + 1 : ℕ) : ℤ) = ((2 ^ v * n : ℕ) : ℤ) := by rw [h]
    push_cast at this
    linarith
  have hn1 : (n : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) h1
  have hn2 : n = 1 := by exact_mod_cast hn1
  subst hn2
  refine ⟨rfl, ?_⟩
  omega

/-- The same for `U_q(n) = n`: `q n − 1 = 2^v n` gives `n = 1` and `q = 2^v + 1`. -/
theorem fixed_point_U (n q v : ℕ) (hn : 0 < n) (h : q * n = 2 ^ v * n + 1) : n = 1 ∧ q = 2 ^ v + 1 := by
  have h1 : (n : ℤ) * (q - 2 ^ v) = 1 := by
    have : ((q * n : ℕ) : ℤ) = ((2 ^ v * n + 1 : ℕ) : ℤ) := by rw [h]
    push_cast at this
    linarith
  have hn1 : (n : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) h1
  have hn2 : n = 1 := by exact_mod_cast hn1
  subst hn2
  refine ⟨rfl, ?_⟩
  omega

end TwoPrimesTwoCycleQ
