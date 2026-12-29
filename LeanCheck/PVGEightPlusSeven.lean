import LeanCheck.PVGEightDivFour
import LeanCheck.PVGEightBlocks

/-!
# At least `n + 7` patterns when `4 ∣ n` and `n ≥ 16`

Let `4 ∣ n` and `n ≥ 8`. Two sites agree in at least `n / 2 + 2` used patterns. A balanced
pattern has few agreeing pairs of sites, and this gives `n + 6` patterns.

Suppose that there are exactly `n + 6` patterns. Then the product of two different columns is
`2` or `-2`. If it is `2`, all patterns that separate the two sites have the largest possible
probability. So the sites fall into blocks of `n / 4 - 1` sites, and every other pattern is
constant on the blocks. Such a pattern exists, and it has the value `1` at `n / 2` sites. So
`n / 4 - 1` divides `n / 2`, and only `n = 8` and `n = 12` are left.

Main results:
* `IsBoundaryLaw.lower_six`: at least `n + 6` patterns if `4 ∣ n` and `n ≥ 8`;
* `IsBoundaryLaw.lower_seven`: at least `n + 7` patterns if `4 ∣ n` and `n ≥ 16`;
* `S_eight`: `S 8 = 14`; `S_twelve_eq`: `S 12 = 18`;
* the bounds for 16, 20, 24 and 28 sites.
-/

open Finset

namespace PVGEight

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s : Finset (V → ℤ)} {p : (V → ℤ) → ℝ}

/-- The used patterns with the value `e` at both sites. -/
def both (s : Finset (V → ℤ)) (i j : V) (e : ℤ) : Finset (V → ℤ) :=
  s.filter fun x => x i = e ∧ x j = e

omit [DecidableEq V] in
theorem IsBoundaryLaw.both_mass (h : IsBoundaryLaw s p) {i j : V} (hij : i ≠ j) {e : ℤ}
    (he : e = 1 ∨ e = -1) :
    4 * ∑ x ∈ both s i j e, p x = 1 + -1 / ((Fintype.card V : ℝ) - 1) := by
  have a : 4 * ∑ x ∈ both s i j e, p x = ∑ x ∈ s, p x
      + e * ∑ x ∈ s, p x * (x i : ℝ) + e * ∑ x ∈ s, p x * (x j : ℝ)
      + ∑ x ∈ s, p x * ((x i : ℝ) * (x j : ℝ)) := by
    rw [both, sum_filter, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rcases he with rfl | rfl <;> rcases h.sign x hx i with h1 | h1 <;>
      rcases h.sign x hx j with h2 | h2 <;> simp [h1, h2] <;> ring
  rw [a, h.total, h.fair, h.fair, h.corr i j hij]; ring

theorem IsBoundaryLaw.both_card (h : IsBoundaryLaw s p) {ν : ℕ} (hn : Fintype.card V = 4 * ν)
    (h2 : 2 ≤ ν) {i j : V} (hij : i ≠ j) {e : ℤ} (he : e = 1 ∨ e = -1) :
    ν + 1 ≤ (both s i j e).card := by
  have m2 : (2 : ℝ) ≤ ν := by exact_mod_cast h2
  have a := h.both_mass hij he
  have b : ∑ x ∈ both s i j e, p x * (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) + 4))
      ≤ ∑ _x ∈ both s i j e, (Fintype.card V : ℝ) :=
    sum_le_sum fun x hx => h.atom_four ⟨ν, hn⟩ (by omega) (mem_filter.mp hx).1
  rw [← sum_mul, sum_const, nsmul_eq_mul, hn] at b
  rw [hn] at a
  push_cast at a b
  have h1 : (4 * (ν : ℝ) - 1) ≠ 0 := by linarith
  have a' : (∑ x ∈ both s i j e, p x) * (4 * (ν : ℝ) - 1) = ν - 1 / 2 := by
    field_simp at a; linarith
  by_contra hc
  have c : ((both s i j e).card : ℝ) ≤ ν := by exact_mod_cast (by omega : (both s i j e).card ≤ ν)
  have d : (∑ x ∈ both s i j e, p x) * ((4 * (ν : ℝ) - 1) * (4 * ν + 4))
      = (ν - 1 / 2) * (4 * ν + 4) := by rw [← mul_assoc, a']
  rw [d] at b
  nlinarith

/-- Two sites agree in at least `n / 2 + 2` patterns. -/
theorem IsBoundaryLaw.agree_four (h : IsBoundaryLaw s p) {ν : ℕ} (hn : Fintype.card V = 4 * ν)
    (h2 : 2 ≤ ν) {i j : V} (hij : i ≠ j) : 2 * ν + 2 ≤ (agree s i j).card := by
  have a := h.both_card hn h2 hij (Or.inl rfl)
  have b := h.both_card hn h2 hij (Or.inr rfl)
  have d : Disjoint (both s i j 1) (both s i j (-1)) := by
    rw [disjoint_left]; intro x hx hy
    have := (mem_filter.mp hx).2.1
    have := (mem_filter.mp hy).2.1
    omega
  have : both s i j 1 ∪ both s i j (-1) ⊆ agree s i j := by
    intro x hx
    rcases mem_union.mp hx with hx | hx <;> obtain ⟨h0, h1, h2⟩ := mem_filter.mp hx <;>
      exact mem_filter.mpr ⟨h0, h1.trans h2.symm⟩
  have := card_le_card this
  rw [card_union_of_disjoint d] at this
  omega

theorem IsBoundaryLaw.gram_ge (h : IsBoundaryLaw s p) {ν : ℕ} (hn : Fintype.card V = 4 * ν)
    (h2 : 2 ≤ ν) {i j : V} (hij : i ≠ j) : (4 * ν + 4 : ℤ) - s.card ≤ gram s i j := by
  have := h.agree_four hn h2 hij
  have := h.isPairLaw.gram_agree i j
  omega

/-- The other products of column `i` have the sum `-s`. -/
theorem IsBoundaryLaw.gram_rest (h : IsBoundaryLaw s p) (hV : 2 ≤ Fintype.card V) (i : V) :
    ∑ j ∈ univ.erase i, gram s i j = -s.card := by
  have := h.isPairLaw.gram_row hV i
  rw [← add_sum_erase _ _ (mem_univ i), h.isPairLaw.gram_self] at this
  linarith

/-- **At least `n + 6` patterns** if `4 ∣ n` and `n ≥ 8`. -/
theorem IsBoundaryLaw.lower_six (h : IsBoundaryLaw s p) (h4 : 4 ∣ Fintype.card V)
    (h8 : 8 ≤ Fintype.card V) : Fintype.card V + 6 ≤ s.card := by
  obtain ⟨ν, hn⟩ := h4
  obtain ⟨i⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have a := h.gram_rest (by omega) i
  have b : ∑ j ∈ univ.erase i, ((4 * ν + 4 : ℤ) - s.card) ≤ ∑ j ∈ univ.erase i, gram s i j :=
    sum_le_sum fun j hj => h.gram_ge hn (by omega) (mem_erase.mp hj).1.symm
  rw [a, sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
    Nat.cast_sub (by omega), hn] at b
  push_cast at b
  by_contra hc
  have c : (s.card : ℤ) ≤ 4 * ν + 5 := by omega
  have v2 : (2 : ℤ) ≤ ν := by omega
  nlinarith

/-- For `n + 6` patterns the products of different columns are `2` or `-2`. -/
theorem IsBoundaryLaw.gram_six (h : IsBoundaryLaw s p) {ν : ℕ} (hn : Fintype.card V = 4 * ν)
    (h2 : 2 ≤ ν) (hs : s.card = 4 * ν + 6) (up : ∀ i j : V, i ≠ j → gram s i j ≤ 2)
    {i j : V} (hij : i ≠ j) : gram s i j = 2 ∨ gram s i j = -2 := by
  have l := h.gram_ge hn h2 hij
  have u := up i j hij
  have e := h.isPairLaw.gram_agree i j
  by_contra hc
  have g0 : gram s i j = 0 := by omega
  have r1 := h.gram_rest (by omega) i
  have r2 := h.gram_rest (by omega) j
  have hK : ((univ.erase i).erase j).card = 4 * ν - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), card_erase_of_mem (mem_univ i),
      card_univ]; omega
  rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), g0] at r1
  rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hij, mem_univ i⟩), gram_comm j i, g0, erase_right_comm]
    at r2
  have low : ∑ k ∈ (univ.erase i).erase j, (-2 : ℤ)
      ≤ ∑ k ∈ (univ.erase i).erase j, (gram s i k + gram s j k) := by
    refine sum_le_sum fun k hk => ?_
    have hk1 := (mem_erase.mp hk).1
    have hk2 := (mem_erase.mp (mem_erase.mp hk).2).1
    have := h.isPairLaw.gram_triple i j k
    have := h.gram_ge hn h2 (Ne.symm hk1)
    have := h.gram_ge hn h2 (Ne.symm hk2)
    omega
  rw [sum_const, hK, sum_add_distrib, nsmul_eq_mul, Nat.cast_sub (by omega)] at low
  push_cast at low
  omega

/-- The number of patterns that separate two sites is at least `n / 2 + 2`. If it is
`n / 2 + 2`, these patterns have the largest possible probability. -/
theorem IsBoundaryLaw.separate (h : IsBoundaryLaw s p) {ν : ℕ} (hn : Fintype.card V = 4 * ν)
    (h2 : 2 ≤ ν) {i j : V} (hij : i ≠ j) :
    2 * ν + 2 ≤ (s.filter fun x => x i ≠ x j).card ∧
    ((s.filter fun x => x i ≠ x j).card = 2 * ν + 2 → ∀ x ∈ s, x i ≠ x j →
      p x * (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) + 4)) = Fintype.card V) := by
  have m2 : (2 : ℝ) ≤ ν := by exact_mod_cast h2
  set D := s.filter fun x => x i ≠ x j with hD
  have nn : ∀ x ∈ D, 0 ≤ (Fintype.card V : ℝ)
      - p x * (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) + 4)) := fun x hx =>
    sub_nonneg.mpr (h.atom_four ⟨ν, hn⟩ (by omega) (mem_filter.mp hx).1)
  have a := h.isPairLaw.mass_agree (by omega) hij
  have t : ∑ x ∈ agree s i j, p x + ∑ x ∈ D, p x = 1 := by
    rw [agree, hD, sum_filter_add_sum_filter_not, h.total]
  have e : ∑ x ∈ D, ((Fintype.card V : ℝ)
      - p x * (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) + 4)))
      = Fintype.card V * (D.card - (2 * ν + 2)) := by
    rw [sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
    have : (∑ x ∈ D, p x) * (2 * ((Fintype.card V : ℝ) - 1)) = Fintype.card V := by
      linear_combination 2 * ((Fintype.card V : ℝ) - 1) * t - a
    have hn' : (Fintype.card V : ℝ) = 4 * ν := by rw [hn]; push_cast; ring
    linear_combination -((Fintype.card V : ℝ) + 4) / 2 * this
      - (Fintype.card V : ℝ) / 2 * hn'
  have n0 : (0 : ℝ) < Fintype.card V := by rw [hn]; push_cast; linarith
  constructor
  · have := sum_nonneg nn
    rw [e] at this
    have := nonneg_of_mul_nonneg_right this n0
    have : ((2 * ν + 2 : ℕ) : ℝ) ≤ D.card := by push_cast; linarith
    exact_mod_cast this
  · intro hc x hx hne
    rw [hc] at e; push_cast at e
    rw [sub_self, mul_zero] at e
    have := (sum_eq_zero_iff_of_nonneg nn).mp e x (mem_filter.mpr ⟨hx, hne⟩)
    linarith

omit [DecidableEq V] in
theorem IsBoundaryLaw.separate_card (h : IsBoundaryLaw s p) (i j : V) :
    2 * ((s.filter fun x => x i ≠ x j).card : ℤ) = s.card - gram s i j := by
  have a := h.isPairLaw.gram_agree i j
  have : (agree s i j).card + (s.filter fun x => x i ≠ x j).card = s.card :=
    card_filter_add_card_filter_not _
  omega

theorem IsBoundaryLaw.gram_le (h : IsBoundaryLaw s p) {ν : ℕ} (hn : Fintype.card V = 4 * ν)
    (h2 : 2 ≤ ν) {i j : V} (hij : i ≠ j) : gram s i j ≤ (s.card : ℤ) - (4 * ν + 4) := by
  have := (h.separate hn h2 hij).1
  have := h.separate_card i j
  omega

omit [DecidableEq V] in
/-- The products of the columns with the weights `n - p x (n - 1) (n + 4)`. -/
theorem IsBoundaryLaw.weighted (h : IsBoundaryLaw s p) (hV : 2 ≤ Fintype.card V) {i j : V}
    (hij : i ≠ j) :
    ∑ x ∈ s, ((Fintype.card V : ℝ)
      - p x * (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) + 4))) * ((x i : ℝ) * x j)
      = Fintype.card V * gram s i j + (Fintype.card V + 4) := by
  have hm : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  have h1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  have c := h.corr i j hij
  rw [eq_div_iff h1] at c
  have e : ∑ x ∈ s, ((Fintype.card V : ℝ)
      - p x * (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) + 4))) * ((x i : ℝ) * x j)
      = Fintype.card V * gram s i j - ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) + 4)
        * ∑ x ∈ s, p x * ((x i : ℝ) * (x j : ℝ)) := by
    rw [gram, mul_sum]; push_cast; rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [e]
  linear_combination -((Fintype.card V : ℝ) + 4) * c

/-- Sites with product `2` have the same products with all other sites. -/
theorem IsBoundaryLaw.gram_same (h : IsBoundaryLaw s p) {ν : ℕ} (hn : Fintype.card V = 4 * ν)
    (h2 : 2 ≤ ν) (hs : s.card = 4 * ν + 6) {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (g : gram s i j = 2) : gram s i k = gram s j k := by
  have n0 : (Fintype.card V : ℝ) ≠ 0 := by
    have : Fintype.card V ≠ 0 := by omega
    exact_mod_cast this
  have a := h.weighted (by omega) hik
  have b := h.weighted (by omega) hjk
  have c := h.separate_card i j
  have e : ∑ x ∈ s, ((Fintype.card V : ℝ)
      - p x * (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) + 4))) * ((x i : ℝ) * x k)
      = ∑ x ∈ s, ((Fintype.card V : ℝ)
      - p x * (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) + 4))) * ((x j : ℝ) * x k) := by
    refine sum_congr rfl fun x hx => ?_
    by_cases hx' : x i = x j
    · rw [hx']
    · rw [(h.separate hn h2 hij).2 (by omega) x hx hx']; simp
  rw [a, b] at e
  have : (gram s i k : ℝ) = gram s j k := mul_left_cancel₀ n0 (by linarith)
  exact_mod_cast this

/-- The block of a site. -/
def blk (s : Finset (V → ℤ)) (i : V) : Finset V := univ.filter fun j => j = i ∨ gram s i j = 2

theorem mem_blk {i j : V} : j ∈ blk s i ↔ j = i ∨ gram s i j = 2 := by simp [blk]

theorem IsBoundaryLaw.blk_eq (h : IsBoundaryLaw s p) {ν : ℕ} (hn : Fintype.card V = 4 * ν)
    (h2 : 2 ≤ ν) (hs : s.card = 4 * ν + 6) {i j : V} (hj : j ∈ blk s i) : blk s j = blk s i := by
  rcases mem_blk.mp hj with rfl | g
  · rfl
  by_cases hij : i = j
  · rw [hij]
  ext k
  rw [mem_blk, mem_blk]
  by_cases hik : i = k
  · subst hik; rw [gram_comm j i, g]; simp
  by_cases hjk : j = k
  · subst hjk; simp [g]
  rw [h.gram_same hn h2 hs hij hik hjk g]
  simp [Ne.symm hik, Ne.symm hjk]

theorem IsBoundaryLaw.blk_card (h : IsBoundaryLaw s p) {ν : ℕ} (hn : Fintype.card V = 4 * ν)
    (h2 : 2 ≤ ν) (hs : s.card = 4 * ν + 6) (i : V) : (blk s i).card + 1 = ν := by
  have a := h.gram_rest (by omega) i
  have b : ∑ j ∈ univ.erase i, gram s i j
      = ∑ j ∈ univ.erase i, ((if gram s i j = 2 then 4 else 0) + (-2 : ℤ)) := by
    refine sum_congr rfl fun j hj => ?_
    have := h.gram_six hn h2 hs (fun a b hab => by have := h.gram_le hn h2 hab; omega)
      (mem_erase.mp hj).1.symm
    rcases this with e | e <;> simp [e]
  have c : blk s i = insert i ((univ.erase i).filter fun j => gram s i j = 2) := by
    ext j; rw [mem_blk]; simp only [mem_insert, mem_filter, mem_erase, mem_univ, and_true]
    tauto
  rw [c, card_insert_of_notMem (by simp)]
  rw [b, sum_add_distrib, ← sum_filter, sum_const, sum_const, card_erase_of_mem (mem_univ i),
    card_univ, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega)] at a
  push_cast at a
  omega

/-- **Exactly `n + 6` patterns** are possible only for `n = 8` and `n = 12`. -/
theorem IsBoundaryLaw.six_sites (h : IsBoundaryLaw s p) {ν : ℕ} (hn : Fintype.card V = 4 * ν)
    (h2 : 2 ≤ ν) (hs : s.card = 4 * ν + 6) : ν = 2 ∨ ν = 3 := by
  have m2 : (2 : ℝ) ≤ ν := by exact_mod_cast h2
  -- a pattern whose probability is not the largest possible one
  obtain ⟨x, hx, hne⟩ : ∃ x ∈ s,
      p x * (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) + 4)) ≠ Fintype.card V := by
    by_contra hc
    push Not at hc
    have := sum_congr rfl hc
    rw [← sum_mul, h.total, sum_const, nsmul_eq_mul, hs, hn] at this
    push_cast at this
    nlinarith
  -- it is constant on the blocks
  have con : ∀ i, ∀ j ∈ blk s i, x j = x i := by
    intro i j hj
    by_cases hij : i = j
    · rw [hij]
    have g : gram s i j = 2 := (mem_blk.mp hj).resolve_left (Ne.symm hij)
    by_contra hd
    have c := h.separate_card i j
    exact hne ((h.separate hn h2 hij).2 (by omega) x hx (Ne.symm hd))
  -- it has the value `1` at `n / 2` sites
  set P : Finset V := univ.filter fun i => x i = 1 with hP
  have cP : P.card = 2 * ν := by
    have b := h.balanced (by omega) hx
    have : ∑ v, x v = ∑ v, ((if x v = 1 then 2 else 0) + (-1 : ℤ)) :=
      sum_congr rfl fun v _ => by rcases h.sign x hx v with e | e <;> simp [e]
    rw [this, sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, hn] at b
    simp only [nsmul_eq_mul] at b; push_cast at b
    rw [← hP] at b
    omega
  have dv : (ν - 1) ∣ P.card := by
    rw [card_eq_sum_card_image (blk s) P]
    refine dvd_sum fun b hb => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    have : (P.filter fun j => blk s j = blk s i) = blk s i := by
      ext j
      rw [mem_filter]
      constructor
      · rintro ⟨-, e⟩; rw [← e]; exact mem_blk.mpr (Or.inl rfl)
      · intro hj
        refine ⟨mem_filter.mpr ⟨mem_univ j, ?_⟩, h.blk_eq hn h2 hs hj⟩
        rw [con i j hj]; exact (mem_filter.mp hi).2
    rw [this]
    have := h.blk_card hn h2 hs i
    exact ⟨1, by omega⟩
  rw [cP] at dv
  obtain ⟨t, rfl⟩ : ∃ t, ν = t + 1 := ⟨ν - 1, by omega⟩
  rw [Nat.add_sub_cancel] at dv
  have d : t ∣ 2 := (Nat.dvd_add_right (Dvd.intro_left 2 rfl : t ∣ 2 * t)).mp (by
    simpa [mul_add] using dv)
  have := Nat.le_of_dvd (by norm_num) d
  omega

/-- **At least `n + 7` patterns** if `4 ∣ n` and `n ≥ 16`. -/
theorem IsBoundaryLaw.lower_seven (h : IsBoundaryLaw s p) (h4 : 4 ∣ Fintype.card V)
    (h16 : 16 ≤ Fintype.card V) : Fintype.card V + 7 ≤ s.card := by
  have a := h.lower_six h4 (by omega)
  by_contra hc
  obtain ⟨ν, hn⟩ := h4
  have := h.six_sites hn (by omega) (by omega)
  omega

theorem S_lower_six {n k : ℕ} (h : HasLaw (Fin n) k) (h4 : 4 ∣ n) (h8 : 8 ≤ n) :
    n + 6 ≤ S n := by
  obtain ⟨s, p, hp, hc⟩ : HasLaw (Fin n) (S n) := Nat.sInf_mem (s := {k | HasLaw (Fin n) k}) ⟨k, h⟩
  have := hp.lower_six (by simpa using h4) (by simpa using h8)
  rw [Fintype.card_fin] at this; omega

theorem S_lower_seven {n k : ℕ} (h : HasLaw (Fin n) k) (h4 : 4 ∣ n) (h16 : 16 ≤ n) :
    n + 7 ≤ S n := by
  obtain ⟨s, p, hp, hc⟩ : HasLaw (Fin n) (S n) := Nat.sInf_mem (s := {k | HasLaw (Fin n) k}) ⟨k, h⟩
  have := hp.lower_seven (by simpa using h4) (by simpa using h16)
  rw [Fintype.card_fin] at this; omega

theorem S_eight : S 8 = 14 :=
  le_antisymm (S_le hasLaw_8) (S_lower_six hasLaw_8 (by norm_num) (by norm_num))
theorem S_twelve_eq : S 12 = 18 :=
  le_antisymm (S_le hasLaw_12) (S_lower_six hasLaw_12 (by norm_num) (by norm_num))
theorem S_sixteen'' : 23 ≤ S 16 ∧ S 16 ≤ 26 :=
  ⟨S_lower_seven hasLaw_16 (by norm_num) (by norm_num), S_le hasLaw_16⟩
theorem S_twenty'' : 27 ≤ S 20 ∧ S 20 ≤ 30 :=
  ⟨S_lower_seven hasLaw_20 (by norm_num) (by norm_num), S_le hasLaw_20⟩
theorem S_twentyfour'' : 31 ≤ S 24 ∧ S 24 ≤ 34 :=
  ⟨S_lower_seven hasLaw_24 (by norm_num) (by norm_num), S_le hasLaw_24⟩
theorem S_twentyeight'' : 35 ≤ S 28 ∧ S 28 ≤ 38 :=
  ⟨S_lower_seven hasLaw_28 (by norm_num) (by norm_num), S_le hasLaw_28⟩

end PVGEight
