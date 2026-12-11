import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# ThreePrimesWindowM75: the window statement for the zones of order 0 (ThreePrimesIII, Section 3.17, part (b))

Claude, Thursday 2026-12-10 (Phoenix).  Abstract form of part (b) of the proposition on chains of
dead zones of order `0` (the restatement of Proposition 3.47 with its scope).

Let `0 < r`, `ρ > 1` with `r (1 + ρ) = 1` (so `ρ = (1 - r)/r` and `r < 1/2`), and let `q : ℕ → ℝ` be a
strictly increasing, positive, unbounded enumeration of the levels.  The zone of order `0` of the
`l`-th level is `[r q l, (1 - r) q l]`.  Assume the conclusion of part (a), in this abstract form:
from some index `N0` on, among any three consecutive links `q i, q (i+1), q (i+2), q (i+3)` at least
one is *broken*, that is `ρ q j < q (j+1)` for some `j` with `i ≤ j ≤ i + 2` (a chain of linked
levels beyond the cutoff has at most three levels).

* `window`: for every `K > ρ ^ 3` there is `x0` such that for every real `x ≥ x0` the window `(x, K x]`
  contains a real number `y` which lies in no zone of order `0`, that is `Free r q y`.

This is the proof of part (b) of the article, case by case: `x` below the zone of the first level whose
zone ends at or after `x` (Case 2 of the article), or `x` inside it, when the free interval after the
chain which contains it is used (Case 1).  The cutoff `q_0(r)` and the proof of (a) for the levels
`p ^ (j ^ 2)` are in the module M74 (`ThreePrimesChainsM74`); part (c) is not formalised.
No `sorry`, no new axiom.
-/

namespace ThreePrimesWindowM75

/-- `y` lies in no zone of order `0` of the levels `q 0, q 1, ...` -/
def Free (r : ℝ) (q : ℕ → ℝ) (y : ℝ) : Prop :=
  ∀ l, ¬ (r * q l ≤ y ∧ y ≤ (1 - r) * q l)

/-- inside a run of linked levels the ratio grows by at most `ρ` per step -/
theorem ratio_run {ρ : ℝ} (hρ : 0 ≤ ρ) (q : ℕ → ℝ) (i j : ℕ)
    (hlink : ∀ m, i ≤ m → m < j → q (m + 1) ≤ ρ * q m) :
    ∀ d, i + d ≤ j → q (i + d) ≤ ρ ^ d * q i := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    have h1 := ih (by omega)
    have h2 := hlink (i + d) (by omega) (by omega)
    calc q (i + (d + 1)) = q ((i + d) + 1) := rfl
      _ ≤ ρ * q (i + d) := h2
      _ ≤ ρ * (ρ ^ d * q i) := by gcongr
      _ = ρ ^ (d + 1) * q i := by ring

theorem window (r ρ K : ℝ) (q : ℕ → ℝ) (hr : 0 < r) (hρ : 1 < ρ) (hrρ : r * (1 + ρ) = 1)
    (hpos : ∀ i, 0 < q i) (hmono : StrictMono q) (htop : ∀ M : ℝ, ∃ i, M < q i)
    (N0 : ℕ) (hchain : ∀ i, N0 ≤ i → ∃ j, i ≤ j ∧ j ≤ i + 2 ∧ ρ * q j < q (j + 1))
    (hK : ρ ^ 3 < K) :
    ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∃ y, x < y ∧ y ≤ K * x ∧ Free r q y := by
  classical
  have h1r : 1 - r = r * ρ := by
    have : r * (1 + ρ) = r + r * ρ := by ring
    linarith
  have hr1 : 0 < 1 - r := by rw [h1r]; positivity
  have hρ1 : 1 < ρ ^ 3 := one_lt_pow₀ hρ (by norm_num)
  refine ⟨(1 - r) * q N0, ?_⟩
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le (mul_pos hr1 (hpos N0)) hx
  have hKx : x < K * x := by nlinarith
  have hex : ∃ i, x ≤ (1 - r) * q i := by
    obtain ⟨i, hi⟩ := htop (x / (1 - r))
    refine ⟨i, ?_⟩
    rw [div_lt_iff₀ hr1] at hi
    linarith
  have hPi : x ≤ (1 - r) * q (Nat.find hex) := Nat.find_spec hex
  have hmin : ∀ m, m < Nat.find hex → (1 - r) * q m < x :=
    fun m hm => not_le.mp (Nat.find_min hex hm)
  generalize hidef : Nat.find hex = i at hPi hmin
  have hiN : N0 ≤ i := by
    by_contra h
    have h' : i < N0 := not_le.mp h
    have h2 : q i < q N0 := hmono h'
    have h3 : (1 - r) * q i < (1 - r) * q N0 := mul_lt_mul_of_pos_left h2 hr1
    linarith
  by_cases hA : x < r * q i
  · -- the zone of the level `i` begins above `x`
    have ht : x < min (r * q i) (K * x) := lt_min hA hKx
    refine ⟨(x + min (r * q i) (K * x)) / 2, by linarith, ?_, ?_⟩
    · have := min_le_right (r * q i) (K * x)
      linarith
    · intro l ⟨h1, h2⟩
      by_cases hl : i ≤ l
      · have hql : q i ≤ q l := hmono.monotone hl
        have hy : (x + min (r * q i) (K * x)) / 2 < r * q i := by
          have := min_le_left (r * q i) (K * x)
          linarith
        have : r * q i ≤ r * q l := mul_le_mul_of_nonneg_left hql hr.le
        linarith
      · have hl := not_le.mp hl
        have := hmin l hl
        linarith
  · -- `x` lies in the zone of the level `i`
    have hA := not_lt.mp hA
    obtain ⟨j0, hj0i, hj0le, hj0⟩ := hchain i hiN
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
    have he1 : x ≤ (1 - r) * q j :=
      calc x ≤ (1 - r) * q i := hPi
        _ ≤ (1 - r) * q j := mul_le_mul_of_nonneg_left (hmono.monotone hjspec.1) hr1.le
    have he2 : (1 - r) * q j < K * x := by
      have h3 : (1 - r) * q j ≤ (1 - r) * (ρ ^ 2 * q i) :=
        mul_le_mul_of_nonneg_left hqj2 hr1.le
      have h4 : (1 - r) * (ρ ^ 2 * q i) = ρ ^ 3 * (r * q i) := by
        rw [h1r]; ring
      have h5 : ρ ^ 3 * (r * q i) ≤ ρ ^ 3 * x :=
        mul_le_mul_of_nonneg_left hA (by positivity)
      nlinarith
    have he3 : (1 - r) * q j < r * q (j + 1) := by
      have h6 := hjspec.2
      have : r * (ρ * q j) < r * q (j + 1) := mul_lt_mul_of_pos_left h6 hr
      calc (1 - r) * q j = r * (ρ * q j) := by rw [h1r]; ring
        _ < r * q (j + 1) := this
    have ht : (1 - r) * q j < min (r * q (j + 1)) (K * x) := lt_min he3 he2
    refine ⟨((1 - r) * q j + min (r * q (j + 1)) (K * x)) / 2, by linarith, ?_, ?_⟩
    · have := min_le_right (r * q (j + 1)) (K * x)
      linarith
    · intro l ⟨h1, h2⟩
      by_cases hl : l ≤ j
      · have hql : q l ≤ q j := hmono.monotone hl
        have : (1 - r) * q l ≤ (1 - r) * q j := mul_le_mul_of_nonneg_left hql hr1.le
        linarith
      · have hl := not_le.mp hl
        have hql : q (j + 1) ≤ q l := hmono.monotone hl
        have : r * q (j + 1) ≤ r * q l := mul_le_mul_of_nonneg_left hql hr.le
        have := min_le_left (r * q (j + 1)) (K * x)
        linarith

end ThreePrimesWindowM75
