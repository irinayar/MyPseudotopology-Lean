import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import LeanCheck.ThreePrimesWindowM75

/-!
# ThreePrimesIntegerWindowM76: the integer window of part (c), Step 3 (restatement of Proposition 3.47)

Claude, Friday 2026-12-11 (Phoenix).  Step 3 of part (c) of the proposition on chains of dead zones of
order `0`, in abstract form and with shifts.

Let `0 < r`, `ρ > 1` with `r (1 + ρ) = 1`, `q : ℕ → ℝ` a strictly increasing, positive, unbounded
enumeration of the levels, and `t : ℕ → ℝ` with `0 ≤ t l ≤ 1` the shifts of the zones, so that the
shifted zone of order `0` of the `l`-th level is `[r q l + t l, (1 - r) q l + t l]`.  Assume

* (a, abstract) from `N0` on, among `ρ q j < q (j+1)` with `i ≤ j ≤ i + 2` at least one holds (a chain
  beyond the cutoff has at most three levels), and
* (gap) from `N1` on, every broken link has a long gap: `ρ q i < q (i+1)` implies
  `r q (i+1) - (1 - r) q i > 2` (the conclusion of Step 1, for large levels, which comes from the
  linear form in logarithms and is *not* proved here).

* `integer_window`: for every `K > ρ ^ 3` there is `k0` such that for every integer `k ≥ k0` there is an
  integer `k'` with `k < k' ≤ K k` which lies in no shifted zone of order `0`.

The passage from the levels `p ^ (j ^ 2)` to the hypotheses (the module M74 for (a), Matveev's theorem
for the gap) is not formalised.  No `sorry`, no new axiom.
-/

namespace ThreePrimesIntegerWindowM76

open ThreePrimesWindowM75

theorem integer_window (r ρ K : ℝ) (q t : ℕ → ℝ) (hr : 0 < r) (hρ : 1 < ρ) (hrρ : r * (1 + ρ) = 1)
    (hpos : ∀ i, 0 < q i) (hmono : StrictMono q) (htop : ∀ M : ℝ, ∃ i, M < q i)
    (ht0 : ∀ l, 0 ≤ t l) (ht1 : ∀ l, t l ≤ 1)
    (N0 N1 : ℕ) (hchain : ∀ i, N0 ≤ i → ∃ j, i ≤ j ∧ j ≤ i + 2 ∧ ρ * q j < q (j + 1))
    (hgap : ∀ i, N1 ≤ i → ρ * q i < q (i + 1) → 2 < r * q (i + 1) - (1 - r) * q i)
    (hK : ρ ^ 3 < K) :
    ∃ k0 : ℝ, ∀ k : ℤ, k0 ≤ (k : ℝ) →
      ∃ k' : ℤ, k < k' ∧ (k' : ℝ) ≤ K * k ∧
        ∀ l, ¬ (r * q l + t l ≤ (k' : ℝ) ∧ (k' : ℝ) ≤ (1 - r) * q l + t l) := by
  classical
  have h1r : 1 - r = r * ρ := by
    have : r * (1 + ρ) = r + r * ρ := by ring
    linarith
  have hr1 : 0 < 1 - r := by rw [h1r]; positivity
  have hρ1 : 1 < ρ ^ 3 := one_lt_pow₀ hρ (by norm_num)
  have hKρ : 0 < K - ρ ^ 3 := by linarith
  set N := max N0 N1 with hN
  refine ⟨max ((1 - r) * q N + 2) ((ρ ^ 3 + 2) / (K - ρ ^ 3) + 1), ?_⟩
  intro k hk
  have hk1 : (1 - r) * q N + 2 ≤ (k : ℝ) := le_trans (le_max_left _ _) hk
  have hk2 : (ρ ^ 3 + 2) / (K - ρ ^ 3) + 1 ≤ (k : ℝ) := le_trans (le_max_right _ _) hk
  have hq0 := hpos 0
  have hkpos : 0 < (k : ℝ) := by
    have : 0 < (1 - r) * q N := mul_pos hr1 (hpos N)
    linarith
  have hkK : (ρ ^ 3 + 2) ≤ (K - ρ ^ 3) * ((k : ℝ) - 1) := by
    have h3 : (ρ ^ 3 + 2) / (K - ρ ^ 3) ≤ (k : ℝ) - 1 := by linarith
    rwa [div_le_iff₀ hKρ, mul_comm] at h3
  -- y = k + 1
  by_cases hfree : ∀ l, ¬ (r * q l + t l ≤ (k : ℝ) + 1 ∧ (k : ℝ) + 1 ≤ (1 - r) * q l + t l)
  · refine ⟨k + 1, by omega, ?_, ?_⟩
    · push_cast
      nlinarith
    · push_cast
      exact hfree
  · have hfree' := not_forall.mp hfree
    obtain ⟨l0, hl0⟩ := hfree'
    have hl0' := not_not.mp hl0
    obtain ⟨hl0a, hl0b⟩ := hl0'
    -- the first level whose shifted zone ends at or after y
    have hex : ∃ i, (k : ℝ) + 1 ≤ (1 - r) * q i + 1 := by
      obtain ⟨i, hi⟩ := htop (k / (1 - r))
      refine ⟨i, ?_⟩
      rw [div_lt_iff₀ hr1] at hi
      linarith
    have hPi : (k : ℝ) + 1 ≤ (1 - r) * q (Nat.find hex) + 1 := Nat.find_spec hex
    have hmin : ∀ m, m < Nat.find hex → (1 - r) * q m + 1 < (k : ℝ) + 1 :=
      fun m hm => not_le.mp (Nat.find_min hex hm)
    generalize hidef : Nat.find hex = i at hPi hmin
    -- i >= N
    have hiN : N ≤ i := by
      by_contra h
      have h' : i < N := not_le.mp h
      have h2 : q i < q N := hmono h'
      have h3 : (1 - r) * q i < (1 - r) * q N := mul_lt_mul_of_pos_left h2 hr1
      linarith
    -- l0 >= i
    have hl0i : i ≤ l0 := by
      by_contra h
      have h' := hmin l0 (not_le.mp h)
      have := ht1 l0
      linarith
    have hy : r * q i ≤ (k : ℝ) + 1 := by
      have hql : q i ≤ q l0 := hmono.monotone hl0i
      have : r * q i ≤ r * q l0 := mul_le_mul_of_nonneg_left hql hr.le
      have := ht0 l0
      linarith
    -- the first broken link j >= i
    obtain ⟨j0, hj0i, hj0le, hj0⟩ := hchain i (le_trans (le_max_left _ _) hiN)
    have hexj : ∃ j, i ≤ j ∧ ρ * q j < q (j + 1) := ⟨j0, hj0i, hj0⟩
    have hjspec := Nat.find_spec hexj
    have hjmin : ∀ m, m < Nat.find hexj → ¬ (i ≤ m ∧ ρ * q m < q (m + 1)) :=
      fun m hm => Nat.find_min hexj hm
    have hjle : Nat.find hexj ≤ j0 := Nat.find_min' hexj ⟨hj0i, hj0⟩
    generalize hjdef : Nat.find hexj = j at hjspec hjmin hjle
    have hlink : ∀ m, i ≤ m → m < j → q (m + 1) ≤ ρ * q m := by
      intro m h1 h2
      have h3 := hjmin m h2
      exact not_lt.mp (fun h4 => h3 ⟨h1, h4⟩)
    have hqj : q j ≤ ρ ^ (j - i) * q i := by
      have := ratio_run (by linarith) q i j hlink (j - i) (by omega)
      have e : i + (j - i) = j := by omega
      rw [e] at this
      exact this
    have hpow : ρ ^ (j - i) ≤ ρ ^ 2 := pow_le_pow_right₀ hρ.le (by omega)
    have hqi := hpos i
    have hqj2 : q j ≤ ρ ^ 2 * q i := by
      calc q j ≤ ρ ^ (j - i) * q i := hqj
        _ ≤ ρ ^ 2 * q i := by gcongr
    -- the bound for the end of the chain
    have hend : (1 - r) * q j ≤ ρ ^ 3 * ((k : ℝ) + 1) := by
      have h3 : (1 - r) * q j ≤ (1 - r) * (ρ ^ 2 * q i) := mul_le_mul_of_nonneg_left hqj2 hr1.le
      have h4 : (1 - r) * (ρ ^ 2 * q i) = ρ ^ 3 * (r * q i) := by rw [h1r]; ring
      have h5 : ρ ^ 3 * (r * q i) ≤ ρ ^ 3 * ((k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
      linarith
    have hgj : 2 < r * q (j + 1) - (1 - r) * q j := hgap j (by omega) hjspec.2
    -- the integer
    set e := (1 - r) * q j + 1 with he
    have hfl1 : (⌊e⌋ : ℝ) ≤ e := Int.floor_le e
    have hfl2 : e < (⌊e⌋ : ℝ) + 1 := Int.lt_floor_add_one e
    have hej : (k : ℝ) + 1 ≤ e := by
      have : (1 - r) * q i ≤ (1 - r) * q j :=
        mul_le_mul_of_nonneg_left (hmono.monotone hjspec.1) hr1.le
      linarith
    refine ⟨⌊e⌋ + 1, ?_, ?_, ?_⟩
    · have : (k : ℝ) < ((⌊e⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · push_cast
      nlinarith
    · intro l ⟨h1, h2⟩
      push_cast at h1 h2
      by_cases hl : l ≤ j
      · have hql : q l ≤ q j := hmono.monotone hl
        have : (1 - r) * q l ≤ (1 - r) * q j := mul_le_mul_of_nonneg_left hql hr1.le
        have := ht1 l
        linarith
      · have hl := not_le.mp hl
        have hql : q (j + 1) ≤ q l := hmono.monotone hl
        have : r * q (j + 1) ≤ r * q l := mul_le_mul_of_nonneg_left hql hr.le
        have := ht0 l
        linarith

end ThreePrimesIntegerWindowM76
