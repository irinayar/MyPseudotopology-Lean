import Mathlib

/-!
# ThreePrimesPoissonReviewM163: finite lemmas of the review of Codex's Poisson bounds at the critical scale

Claude, Monday 2026-12-28 (Phoenix). Codex (PoissonBounds, 28 December 2026) bounds the total variation between the
bin counts of levels near the boundary of the strict ball and a Poisson-plus-Bernoulli law. This module formalises the
finite steps of Claude's review:

* `l1_normalise`: `∑ |n/S - q/T| ≤ (∑ |n - q| + |S - T|)/T` (children to parents: `(2l+1)/B_j`);
* `K`, `K_two`, `K_three`, `K_four`, `K_bound` (`2·3^j K_j ≤ 2^j 3^{j²}`, i.e. `K_j ≤ (2/3)^j Q_j/2`);
* `inBall`, `ball_two` (brute-force count 17 of the strict ball at depth 2, `r = 1/3`);
* `obstruction_two`, `obstruction_three`, `obstruction_gap` (`j ≥ 2`), `obstruction_earlier` (the residue `Q_j/3 - 3`);
* `grid_count` (at most `L/h + 1` grid points in an interval of length `L`).

Not formalised: the probabilistic coupling, the Poisson approximation and the assembly of the bound. No `sorry`, no new axiom.
-/

namespace ThreePrimesPoissonReviewM163

open Finset

/-- Normalisation in `ℓ¹`: if `n ≥ 0` has total `S > 0` and `q` has total `T > 0`, then
`∑ |n a / S - q a / T| ≤ (∑ |n a - q a| + |S - T|) / T`.  With `q = B_j π_i` this is the step from
uniform children to uniform parents (here `|S - T| ≤ K` and `∑ |n - q| ≤ K (4l+1)`). -/
theorem l1_normalise {α : Type*} (s : Finset α) (n q : α → ℝ) (hn : ∀ a ∈ s, 0 ≤ n a)
    (hS : 0 < ∑ a ∈ s, n a) (hT : 0 < ∑ a ∈ s, q a) :
    ∑ a ∈ s, |n a / (∑ b ∈ s, n b) - q a / (∑ b ∈ s, q b)|
      ≤ ((∑ a ∈ s, |n a - q a|) + |(∑ b ∈ s, n b) - ∑ b ∈ s, q b|) / (∑ b ∈ s, q b) := by
  set S := ∑ b ∈ s, n b with hSdef
  set T := ∑ b ∈ s, q b with hTdef
  have key : ∀ a ∈ s, |n a / S - q a / T| ≤ n a * (|S - T| / (S * T)) + |n a - q a| / T := by
    intro a ha
    have h1 : n a / S - q a / T = n a * ((T - S) / (S * T)) + (n a - q a) / T := by
      field_simp; ring
    rw [h1]
    calc |n a * ((T - S) / (S * T)) + (n a - q a) / T|
        ≤ |n a * ((T - S) / (S * T))| + |(n a - q a) / T| := abs_add_le _ _
      _ = n a * (|S - T| / (S * T)) + |n a - q a| / T := by
          rw [abs_mul, abs_of_nonneg (hn a ha), abs_div, abs_div, abs_of_pos (mul_pos hS hT),
            abs_of_pos hT, abs_sub_comm]
  calc ∑ a ∈ s, |n a / S - q a / T|
      ≤ ∑ a ∈ s, (n a * (|S - T| / (S * T)) + |n a - q a| / T) := sum_le_sum key
    _ = S * (|S - T| / (S * T)) + (∑ a ∈ s, |n a - q a|) / T := by
        rw [sum_add_distrib, ← sum_mul, ← sum_div]
    _ = ((∑ a ∈ s, |n a - q a|) + |S - T|) / T := by
        field_simp; ring

/-- The ternary strict counts at `r = 1/3`: `K₁ = 1`, `K_{i+1} = 2·3^{2i} K_i - 1`. -/
def K : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | (i + 1) => 2 * 3 ^ (2 * i) * K i - 1

theorem K_two : K 2 = 17 := by decide +kernel
theorem K_three : K 3 = 2753 := by decide +kernel
theorem K_four : K 4 = 4013873 := by decide +kernel

/-- `K_j ≤ (2/3)^j Q_j / 2`, in integers: `2·3^j·K_j ≤ 2^j·3^{j²}` for `j ≥ 1`. -/
theorem K_bound : ∀ j : ℕ, 1 ≤ j → 2 * 3 ^ j * K j ≤ 2 ^ j * 3 ^ (j ^ 2)
  | 0, h => absurd h (by norm_num)
  | 1, _ => by decide
  | (i + 2), _ => by
    have ih := K_bound (i + 1) (by omega)
    have hK : K (i + 2) ≤ 2 * 3 ^ (2 * (i + 1)) * K (i + 1) := by
      show 2 * 3 ^ (2 * (i + 1)) * K (i + 1) - 1 ≤ _
      omega
    have e1 : (i + 2) ^ 2 = (i + 1) ^ 2 + 2 * (i + 1) + 1 := by ring
    calc 2 * 3 ^ (i + 2) * K (i + 2) ≤ 2 * 3 ^ (i + 2) * (2 * 3 ^ (2 * (i + 1)) * K (i + 1)) :=
          Nat.mul_le_mul_left _ hK
      _ = (2 * 3 ^ (i + 1) * K (i + 1)) * (2 * 3 ^ (2 * (i + 1) + 1)) := by ring
      _ ≤ (2 ^ (i + 1) * 3 ^ ((i + 1) ^ 2)) * (2 * 3 ^ (2 * (i + 1) + 1)) :=
          Nat.mul_le_mul_right _ ih
      _ = 2 ^ (i + 2) * 3 ^ ((i + 2) ^ 2) := by rw [e1]; ring

/-- Strict ball at `r = 1/3`, levels `1..j`, as a decidable predicate on residues. -/
def inBall (j x : ℕ) : Prop :=
  ∀ i ∈ Finset.Icc 1 j, 3 * min (x % 3 ^ (i ^ 2)) (3 ^ (i ^ 2) - x % 3 ^ (i ^ 2)) < 3 ^ (i ^ 2)

instance (j x : ℕ) : Decidable (inBall j x) := by unfold inBall; infer_instance

/-- Brute-force count of the strict ball at depth 2 (all 81 residues): 17 = `K 2`. -/
theorem ball_two : ((Finset.range 81).filter (inBall 2)).card = 17 := by decide +kernel

/-- The obstruction residue `x = Q_j/3 - 3` at depths 2 and 3 lies in the strict ball, with
`Q_j - 3x = 9` (gap `3/Q_j`, scaled gap `1/3` at `N = Q_j/9`). -/
theorem obstruction_two : inBall 2 24 ∧ 3 ^ 4 - 3 * 24 = 9 := by decide +kernel
theorem obstruction_three : inBall 3 6558 ∧ 3 ^ 9 - 3 * 6558 = 9 := by decide +kernel

/-- In general: `3 (3^{j²-1} - 3) + 9 = 3^{j²}` for `j ≥ 2` (false at `j = 1`). -/
theorem obstruction_gap (j : ℕ) (hj : 2 ≤ j) : 3 * (3 ^ (j ^ 2 - 1) - 3) + 9 = 3 ^ (j ^ 2) := by
  have h4 : 2 ^ 2 ≤ j ^ 2 := Nat.pow_le_pow_left hj 2
  have h2 : 3 ≤ 3 ^ (j ^ 2 - 1) := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (j ^ 2 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 3 ^ (j ^ 2) = 3 * 3 ^ (j ^ 2 - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

/-- Earlier levels: for `1 ≤ i < j`, `x = 3^{j²-1} - 3 ≡ -3 (mod 3^{i²})`, i.e. `x + 3 ≡ 0`. -/
theorem obstruction_earlier (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
    3 ^ (i ^ 2) ∣ (3 ^ (j ^ 2 - 1) - 3) + 3 := by
  have hsq : (i + 1) ^ 2 ≤ j ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have e1 : (i + 1) ^ 2 = i ^ 2 + 2 * i + 1 := by ring
  have h4 : 2 ^ 2 ≤ j ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : 3 ≤ 3 ^ (j ^ 2 - 1) := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (j ^ 2 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : (3 ^ (j ^ 2 - 1) - 3) + 3 = 3 ^ (j ^ 2 - 1) := by omega
  rw [this]
  exact Nat.pow_dvd_pow 3 (by omega)

/-- Grid count: among `k < M`, those with `c + k h` in an interval of length `L` number at most `L/h + 1`. -/
theorem grid_count (M : ℕ) (c h u L : ℝ) (hh : 0 < h) (hL : 0 ≤ L) :
    (((Finset.range M).filter (fun k : ℕ => u ≤ c + k * h ∧ c + k * h ≤ u + L)).card : ℝ) ≤ L / h + 1 := by
  set A := (Finset.range M).filter (fun k : ℕ => u ≤ c + k * h ∧ c + k * h ≤ u + L) with hA
  rcases A.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ L / h := div_nonneg hL hh.le
    linarith
  · set lo := A.min' hne
    set hi := A.max' hne
    have hlo : lo ∈ A := A.min'_mem hne
    have hhi : hi ∈ A := A.max'_mem hne
    have hsub : A ⊆ Finset.Icc lo hi := by
      intro k hk
      rw [Finset.mem_Icc]
      exact ⟨A.min'_le k hk, A.le_max' k hk⟩
    have hcard : (A.card : ℝ) ≤ ((hi + 1 - lo : ℕ) : ℝ) := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      exact_mod_cast this
    have hle : lo ≤ hi := A.min'_le hi hhi
    rw [hA, Finset.mem_filter] at hlo hhi
    have hdiff : ((hi : ℝ) - lo) * h ≤ L := by nlinarith [hlo.2.1, hlo.2.2, hhi.2.1, hhi.2.2]
    have hdiv : (hi : ℝ) - lo ≤ L / h := by rw [le_div_iff₀ hh]; exact hdiff
    calc (A.card : ℝ) ≤ ((hi + 1 - lo : ℕ) : ℝ) := hcard
      _ = (hi : ℝ) - lo + 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      _ ≤ L / h + 1 := by linarith

end ThreePrimesPoissonReviewM163
