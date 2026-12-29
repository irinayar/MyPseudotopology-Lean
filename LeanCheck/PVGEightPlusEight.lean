import LeanCheck.PVGEightPlusSeven
import LeanCheck.PVGEightSites

/-!
# At least `n + 8` patterns when `4 ∣ n` and `n ≥ 16`

Suppose that a law on `n = 4 ν` sites has `n + 7` patterns. Let `M` be the largest possible
probability of a pattern. Give the pattern `x` the weight `1 - p x / M`. For these weights the
distance of two sites is a whole number: it is the number of patterns that separate them, minus
`2 ν + 2`. It is at most `3`. `PVGEightSites` shows that then `n = 20`, that at least 21 patterns
have a positive weight, and that two sites have the distance `0`. These two sites are separated
by 12 patterns of the weight `0`. So there are at least 33 patterns, but `n + 7 = 27`.

Main results:
* `IsBoundaryLaw.lower_eight`, `S_lower_eight`;
* the bounds for 16, 20, 24 and 28 sites.
-/

open Finset

namespace PVGEight

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s : Finset (V → ℤ)} {p : (V → ℤ) → ℝ}

/-- The weight `1 - p x / M`. -/
noncomputable def dev (V : Type*) [Fintype V] (p : (V → ℤ) → ℝ) (x : V → ℤ) : ℝ :=
  1 - p x * (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) + 4)) / Fintype.card V

theorem IsBoundaryLaw.dev_nonneg (h : IsBoundaryLaw s p) (h4 : 4 ∣ Fintype.card V)
    (hV : 2 ≤ Fintype.card V) {x : V → ℤ} (hx : x ∈ s) : 0 ≤ dev V p x := by
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have := h.atom_four h4 hV hx
  rw [dev, sub_nonneg, div_le_one n0]; exact this

/-- The number of patterns that separate two sites, minus `2 ν + 2` (`0` for equal sites). -/
def gap (s : Finset (V → ℤ)) (ν : ℕ) (i j : V) : ℕ :=
  (s.filter fun x => x i ≠ x j).card - (2 * ν + 2)

omit [Fintype V] [DecidableEq V] in
theorem gap_self (s : Finset (V → ℤ)) (ν : ℕ) (i : V) : gap s ν i i = 0 := by simp [gap]

omit [Fintype V] [DecidableEq V] in
theorem gap_comm (s : Finset (V → ℤ)) (ν : ℕ) (i j : V) : gap s ν i j = gap s ν j i := by
  simp only [gap, ne_comm]

/-- The weighted distance of two sites. -/
theorem IsBoundaryLaw.dev_sep (h : IsBoundaryLaw s p) {ν : ℕ} (hn : Fintype.card V = 4 * ν)
    (h2 : 2 ≤ ν) (i j : V) : ∑ x ∈ s, dev V p x * sepBy i j x = gap s ν i j := by
  have m2 : (2 : ℝ) ≤ ν := by exact_mod_cast h2
  by_cases hij : i = j
  · subst hij; rw [gap_self]; simp [sepBy]
  have c := (h.separate hn h2 hij).1
  have a := h.isPairLaw.mass_agree (by omega) hij
  set E := s.filter fun x => x i ≠ x j with hE
  have t : ∑ x ∈ agree s i j, p x + ∑ x ∈ E, p x = 1 := by
    rw [agree, hE, sum_filter_add_sum_filter_not, h.total]
  have e : ∑ x ∈ s, dev V p x * sepBy i j x = ∑ x ∈ E, dev V p x := by
    rw [hE, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    unfold sepBy; by_cases q : x i = x j <;> simp [q]
  have hn' : (Fintype.card V : ℝ) = 4 * ν := by rw [hn]; push_cast; ring
  have b : (∑ x ∈ E, p x) * (2 * (4 * (ν : ℝ) - 1)) = 4 * ν := by
    rw [hn'] at a
    linear_combination 2 * (4 * (ν : ℝ) - 1) * t - a
  rw [e, gap, ← hE, Nat.cast_sub c]
  simp only [dev, sum_sub_distrib, ← sum_div, ← sum_mul, sum_const, nsmul_eq_mul, mul_one]
  rw [hn']; push_cast
  have v0 : (ν : ℝ) ≠ 0 := by linarith
  field_simp
  linear_combination -(((ν : ℝ) + 1) / 2) * b

/-- The patterns of positive weight form a system as in `PVGEightSites`. -/
theorem IsBoundaryLaw.sites (h : IsBoundaryLaw s p) {ν : ℕ} (hn : Fintype.card V = 4 * ν)
    (h4 : 4 ≤ ν) (hs : s.card = 4 * ν + 7) :
    Sites (s.filter fun x => 0 < dev V p x) (dev V p) (gap s ν) ν := by
  have m2 : (4 : ℝ) ≤ ν := by exact_mod_cast h4
  have v0 : (ν : ℝ) ≠ 0 := by linarith
  have cut : ∀ f : (V → ℤ) → ℝ, ∑ x ∈ s.filter (fun x => 0 < dev V p x), dev V p x * f x
      = ∑ x ∈ s, dev V p x * f x := by
    intro f
    refine sum_filter_of_ne fun x hx hne => ?_
    refine lt_of_le_of_ne (h.dev_nonneg ⟨ν, hn⟩ (by omega) hx) fun q => hne ?_
    rw [← q, zero_mul]
  -- the distance and the product of two columns
  have link : ∀ i j : V, i ≠ j → 2 * (gap s ν i j : ℤ) = 3 - gram s i j := by
    intro i j hij
    have a := (h.separate hn (by omega) hij).1
    have b := h.separate_card i j
    rw [gap]; omega
  refine ⟨hn, h4, fun x hx => h.sign x (mem_filter.mp hx).1, fun x hx => (mem_filter.mp hx).2,
    ?_, fun i j => ?_, fun i j => ?_, fun i j k => ?_, fun i => ?_,
    fun x hx => h.balanced (by omega) (mem_filter.mp hx).1⟩
  · have := cut fun _ => 1
    simp only [mul_one] at this
    rw [this]
    simp only [dev, sum_sub_distrib, ← sum_div, ← sum_mul, sum_const, nsmul_eq_mul, mul_one,
      h.total, hs, hn]
    push_cast; field_simp; ring
  · rw [cut, h.dev_sep hn (by omega)]
  · by_cases hij : i = j
    · subst hij; rw [gap_self]; omega
    · have := link i j hij; have := h.gram_ge hn (by omega) hij; omega
  · by_cases hij : i = j
    · subst hij; rw [gap_self, zero_add]; exact ⟨_, rfl⟩
    by_cases hjk : j = k
    · subst hjk; rw [gap_self, add_zero]; exact ⟨_, rfl⟩
    by_cases hik : i = k
    · subst hik; rw [gap_self, add_zero, gap_comm s ν j i]; exact ⟨_, rfl⟩
    have a := link i j hij; have b := link j k hjk; have c := link i k hik
    obtain ⟨q, hq⟩ := h.isPairLaw.gram_triple i j k
    rw [hs] at hq; push_cast at hq
    rw [Nat.even_iff]; omega
  · have a := h.gram_rest (by omega) i
    have b : 2 * ∑ j ∈ univ.erase i, (gap s ν i j : ℤ) = ∑ j ∈ univ.erase i, (3 - gram s i j) := by
      rw [mul_sum]; exact sum_congr rfl fun j hj => link i j (mem_erase.mp hj).1.symm
    rw [sum_sub_distrib, a, sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
      Nat.cast_sub (by omega), hn, hs] at b
    rw [← add_sum_erase _ _ (mem_univ i), gap_self, zero_add]
    push_cast at b
    have : ((∑ j ∈ univ.erase i, gap s ν i j : ℕ) : ℤ) = 8 * ν + 2 := by push_cast; linarith
    exact_mod_cast this

/-- There is no law with exactly `n + 7` patterns if `4 ∣ n` and `n ≥ 16`. -/
theorem IsBoundaryLaw.not_seven (h : IsBoundaryLaw s p) {ν : ℕ} (hn : Fintype.card V = 4 * ν)
    (h4 : 4 ≤ ν) : s.card ≠ 4 * ν + 7 := by
  intro hs
  obtain ⟨rfl, many, i, j, hij, g⟩ := (h.sites hn h4 hs).main
  have a := (h.separate hn (by omega) hij).1
  have c : (s.filter fun x => x i ≠ x j).card = 2 * 5 + 2 := by rw [gap] at g; omega
  have d : Disjoint (s.filter fun x => 0 < dev V p x) (s.filter fun x => x i ≠ x j) := by
    rw [disjoint_left]; intro x hx hy
    obtain ⟨hs', hd⟩ := mem_filter.mp hx
    have := (h.separate hn (by omega) hij).2 c x hs' (mem_filter.mp hy).2
    have n0 : (Fintype.card V : ℝ) ≠ 0 := by rw [hn]; norm_num
    rw [dev, this, div_self n0, sub_self] at hd
    exact lt_irrefl _ hd
  have u := card_le_card (union_subset (filter_subset (fun x => 0 < dev V p x) s)
    (filter_subset (fun x => x i ≠ x j) s))
  rw [card_union_of_disjoint d, c] at u
  omega

/-- **At least `n + 8` patterns** if `4 ∣ n` and `n ≥ 16`. -/
theorem IsBoundaryLaw.lower_eight (h : IsBoundaryLaw s p) (h4 : 4 ∣ Fintype.card V)
    (h16 : 16 ≤ Fintype.card V) : Fintype.card V + 8 ≤ s.card := by
  have a := h.lower_seven h4 h16
  obtain ⟨ν, hn⟩ := h4
  have := h.not_seven hn (by omega)
  omega

theorem S_lower_eight {n k : ℕ} (h : HasLaw (Fin n) k) (h4 : 4 ∣ n) (h16 : 16 ≤ n) :
    n + 8 ≤ S n := by
  obtain ⟨s, p, hp, hc⟩ : HasLaw (Fin n) (S n) := Nat.sInf_mem (s := {k | HasLaw (Fin n) k}) ⟨k, h⟩
  have := hp.lower_eight (by simpa using h4) (by simpa using h16)
  rw [Fintype.card_fin] at this; omega

theorem S_sixteen_eight : 24 ≤ S 16 ∧ S 16 ≤ 26 :=
  ⟨S_lower_eight hasLaw_16 (by norm_num) (by norm_num), S_le hasLaw_16⟩
theorem S_twenty_eight : 28 ≤ S 20 ∧ S 20 ≤ 30 :=
  ⟨S_lower_eight hasLaw_20 (by norm_num) (by norm_num), S_le hasLaw_20⟩
theorem S_twentyfour_eight : 32 ≤ S 24 ∧ S 24 ≤ 34 :=
  ⟨S_lower_eight hasLaw_24 (by norm_num) (by norm_num), S_le hasLaw_24⟩
theorem S_twentyeight_eight : 36 ≤ S 28 ∧ S 28 ≤ 38 :=
  ⟨S_lower_eight hasLaw_28 (by norm_num) (by norm_num), S_le hasLaw_28⟩

end PVGEight
