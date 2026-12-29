import LeanCheck.PVGEightReduced

/-!
# The counting argument

`m` is `4` minus the number of full groups. The vectors `t x` lie in a space of dimension
`m + 1`. We show for `m = 1, 2, 3, 4` that such vectors do not exist.
-/

open Finset Module

namespace PVGEight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {κ : Type*} [DecidableEq κ] [Fintype κ]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

omit [DecidableEq κ] [Fintype κ] in
/-- The weight of a vector. -/
noncomputable def wt (ν : ℕ) (t : κ → E) (x : κ) : ℝ := 1 / ((ν : ℝ) + ⟪t x, t x⟫)

/-- The vectors with product `0` with all full groups. -/
structure Red (ν m : ℕ) (t : κ → E) (ω : E) : Prop where
  int : ∀ x y, x ≠ y → ∃ z : ℤ, ⟪t x, t y⟫ = z
  one : ∀ x, ⟪t x, ω⟫ = 1
  norm : ⟪ω, ω⟫ = (m : ℝ) - 1 / ν
  big : ∀ x, 1 < ⟪t x, t x⟫
  mass : ∑ x, wt ν t x = (m : ℝ) - 1 / ν

variable {ν m : ℕ} {t : κ → E} {ω : E}

/-- The excess `(a - 1) / (ν + a)`. -/
theorem exc_low {n a r : ℝ} (hn : 0 < n) (hr : 0 < r) (h : r ≤ a) :
    (r - 1) / (n + r) ≤ 1 - (n + 1) * (1 / (n + a)) := by
  have : 1 - (n + 1) * (1 / (n + a)) = (a - 1) / (n + a) := by
    have : n + a ≠ 0 := by linarith
    field_simp; ring
  rw [this, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

omit [DecidableEq κ] in
theorem Red.wt_pos (h : Red ν m t ω) (x : κ) : 0 < wt ν t x := by
  have := h.big x
  have : (0 : ℝ) ≤ ν := by positivity
  unfold wt; positivity

omit [DecidableEq κ] in
theorem Red.exc_pos (h : Red ν m t ω) (hν : 0 < ν) (x : κ) : 0 < 1 - ((ν : ℝ) + 1) * wt ν t x := by
  have := h.big x
  have n0 : (0 : ℝ) < ν := by exact_mod_cast hν
  rw [wt, sub_pos, mul_one_div, div_lt_one (by linarith)]; linarith

omit [DecidableEq κ] in
theorem Red.exc_sum (h : Red ν m t ω) :
    ∑ x, (1 - ((ν : ℝ) + 1) * wt ν t x)
      = Fintype.card κ - ((ν : ℝ) + 1) * ((m : ℝ) - 1 / ν) := by
  rw [sum_sub_distrib, ← mul_sum, h.mass]; simp

omit [DecidableEq κ] in
theorem Red.exc_ge (_ : Red ν m t ω) (hν : 0 < ν) {r : ℝ} (hr : 0 < r) {x : κ}
    (hx : r ≤ ⟪t x, t x⟫) : (r - 1) / ((ν : ℝ) + r) ≤ 1 - ((ν : ℝ) + 1) * wt ν t x :=
  exc_low (by exact_mod_cast hν) hr hx

/-- Lower bound for the excess of the vectors outside `L`. -/
theorem Red.exc_compl (h : Red ν m t ω) (hν : 0 < ν) {r : ℝ} (hr : 0 < r) (L : Finset κ)
    (hL : ∀ x, x ∉ L → r ≤ ⟪t x, t x⟫) :
    ((Fintype.card κ : ℝ) - L.card) * ((r - 1) / ((ν : ℝ) + r))
      ≤ ∑ x ∈ Lᶜ, (1 - ((ν : ℝ) + 1) * wt ν t x) := by
  have : ∑ x ∈ Lᶜ, (r - 1) / ((ν : ℝ) + r) ≤ ∑ x ∈ Lᶜ, (1 - ((ν : ℝ) + 1) * wt ν t x) :=
    sum_le_sum fun x hx => h.exc_ge hν hr (hL x (mem_compl.mp hx))
  rwa [sum_const, card_compl, nsmul_eq_mul, Nat.cast_sub (card_le_univ L)] at this

/-- The threshold `29 / 20`. -/
theorem Red.low (h : Red ν m t ω) [FiniteDimensional ℝ E] (hm : m ≤ 3) (hE : finrank ℝ E ≤ m + 1) :
    (univ.filter fun x => ⟪t x, t x⟫ < 29 / 20).card ≤ m + 1 := by
  refine le_trans (low_card t ω (W := 3) (r := 29 / 20) (α := 5) (β := 6) _ (by norm_num) ?_
    (fun x _ => h.one x) (fun x _ y _ => h.int x y) (fun x _ => h.big x)
    (fun x hx => (mem_filter.mp hx).2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hE
  rw [h.norm]
  have : (m : ℝ) ≤ 3 := by exact_mod_cast hm
  have : (0 : ℝ) ≤ 1 / ν := by positivity
  linarith

theorem Red.low_two (h : Red ν 2 t ω) [FiniteDimensional ℝ E] (hE : finrank ℝ E ≤ 3) :
    (univ.filter fun x => ⟪t x, t x⟫ < 3 / 2).card ≤ 3 := by
  refine le_trans (low_card t ω (W := 2) (r := 3 / 2) (α := 1) (β := 1) _ (by norm_num) ?_
    (fun x _ => h.one x) (fun x _ y _ => h.int x y) (fun x _ => h.big x)
    (fun x hx => (mem_filter.mp hx).2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hE
  rw [h.norm]
  have : (0 : ℝ) ≤ 1 / ν := by positivity
  push_cast; linarith

theorem Red.low_four (h : Red ν 4 t ω) [FiniteDimensional ℝ E] (hE : finrank ℝ E ≤ 5) :
    (univ.filter fun x => ⟪t x, t x⟫ < 7 / 5).card ≤ 5 := by
  refine le_trans (low_card t ω (W := 4) (r := 7 / 5) (α := 1) (β := 1) _ (by norm_num) ?_
    (fun x _ => h.one x) (fun x _ y _ => h.int x y) (fun x _ => h.big x)
    (fun x hx => (mem_filter.mp hx).2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hE
  rw [h.norm]
  have : (0 : ℝ) ≤ 1 / ν := by positivity
  push_cast; linarith

/-- If a group has more than `ν + 1` elements: `m = 2, 3`. -/
theorem Red.unsat (h : Red ν m t ω) [FiniteDimensional ℝ E] (hν : 4 ≤ ν) (h2 : 2 ≤ m) (h3 : m ≤ 3)
    (hE : finrank ℝ E ≤ m + 1) (hc : Fintype.card κ < m * (ν + 1)) : False := by
  have n4 : (4 : ℝ) ≤ ν := by exact_mod_cast hν
  have hn : 0 < ν := by omega
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast h2
  have S := h.exc_sum
  have c1 : (Fintype.card κ : ℝ) + 1 ≤ m * ((ν : ℝ) + 1) := by exact_mod_cast hc
  have e : ((ν : ℝ) + 1) * ((m : ℝ) - 1 / ν) = m * ((ν : ℝ) + 1) - 1 - 1 / ν := by
    field_simp; ring
  have i4 : 1 / (ν : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) n4
  have cc : Fintype.card κ + 1 = m * (ν + 1) := by
    by_contra hne
    have : Fintype.card κ + 2 ≤ m * (ν + 1) := by omega
    have : (Fintype.card κ : ℝ) + 2 ≤ m * ((ν : ℝ) + 1) := by exact_mod_cast this
    have : 0 ≤ ∑ x, (1 - ((ν : ℝ) + 1) * wt ν t x) := sum_nonneg fun x _ => (h.exc_pos hn x).le
    linarith
  have cc' : (Fintype.card κ : ℝ) + 1 = m * ((ν : ℝ) + 1) := by exact_mod_cast cc
  set L := univ.filter fun x => ⟪t x, t x⟫ < 29 / 20 with hL
  have hl := h.low h3 hE
  have hl' : (L.card : ℝ) ≤ m + 1 := by exact_mod_cast hl
  have A := h.exc_compl hn (r := 29 / 20) (by norm_num) L (fun x hx => by
    by_contra hh; exact hx (mem_filter.mpr ⟨mem_univ _, not_le.mp hh⟩))
  have B : ∑ x ∈ Lᶜ, (1 - ((ν : ℝ) + 1) * wt ν t x) ≤ ∑ x, (1 - ((ν : ℝ) + 1) * wt ν t x) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => (h.exc_pos hn x).le
  have T : ∑ x, (1 - ((ν : ℝ) + 1) * wt ν t x) = 1 / ν := by rw [S, e]; linarith
  have C : (2 * (ν : ℝ) - 2) * ((29 / 20 - 1) / ((ν : ℝ) + 29 / 20))
      ≤ ((Fintype.card κ : ℝ) - L.card) * ((29 / 20 - 1) / ((ν : ℝ) + 29 / 20)) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith
  have D : 1 / (ν : ℝ) < (2 * (ν : ℝ) - 2) * ((29 / 20 - 1) / ((ν : ℝ) + 29 / 20)) := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith

/-- With all groups full, the second moments give the following identity. -/
def Exc (ν : ℕ) (t : κ → E) : Prop :=
  ∀ x, ∑ y ∈ univ.erase x, wt ν t y * (⟪t y, t x⟫ * (⟪t y, t x⟫ - 1))
    = ν * (1 - ((ν : ℝ) + 1) * wt ν t x)

theorem int_pred (z : ℤ) : ∃ k : ℤ, z * (z - 1) = 2 * k ∧ 0 ≤ k := by
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self z
  refine ⟨k, by omega, ?_⟩
  have : 0 ≤ z * (z - 1) := by
    rcases le_or_gt z 0 with h | h
    · nlinarith
    · nlinarith
  omega

/-- Every vector has a product other than `0` and `1` with some other vector. -/
theorem Red.partner (h : Red ν m t ω) (hν : 0 < ν) (hx : Exc ν t) (x : κ) :
    ∃ y, y ≠ x ∧ 2 ≤ ⟪t y, t x⟫ * (⟪t y, t x⟫ - 1)
      ∧ 2 * wt ν t y ≤ ν * (1 - ((ν : ℝ) + 1) * wt ν t x) := by
  have n0 : (0 : ℝ) < ν := by exact_mod_cast hν
  have pos := mul_pos n0 (h.exc_pos hν x)
  rw [← hx x] at pos
  have key : ∀ y ∈ univ.erase x, ∃ k : ℤ, ⟪t y, t x⟫ * (⟪t y, t x⟫ - 1) = 2 * k ∧ 0 ≤ k := by
    intro y hy
    obtain ⟨z, hz⟩ := h.int y x (ne_of_mem_erase hy)
    obtain ⟨k, hk, k0⟩ := int_pred z
    exact ⟨k, by rw [hz]; exact_mod_cast hk, k0⟩
  have nn : ∀ y ∈ univ.erase x, 0 ≤ wt ν t y * (⟪t y, t x⟫ * (⟪t y, t x⟫ - 1)) := by
    intro y hy
    obtain ⟨k, hk, k0⟩ := key y hy
    rw [hk]
    have : (0 : ℝ) ≤ k := by exact_mod_cast k0
    exact mul_nonneg (h.wt_pos y).le (by linarith)
  obtain ⟨y, hy, hy'⟩ := exists_lt_of_sum_lt (s := univ.erase x) (f := fun _ => (0 : ℝ))
    (g := fun y => wt ν t y * (⟪t y, t x⟫ * (⟪t y, t x⟫ - 1))) (by
    rw [sum_const_zero]; exact pos)
  obtain ⟨k, hk, k0⟩ := key y hy
  have k1 : 1 ≤ k := by
    by_contra hh
    obtain rfl : k = 0 := by omega
    rw [hk] at hy'; norm_num at hy'
  have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
  refine ⟨y, ne_of_mem_erase hy, by rw [hk]; linarith, ?_⟩
  rw [← hx x]
  refine le_trans ?_ (single_le_sum nn hy)
  rw [hk]
  nlinarith [h.wt_pos y]

/-- The weighted count of the pairs with a product other than `0` and `1`. -/
theorem Red.count (h : Red ν m t ω) (hν : 0 < ν) (hx : Exc ν t) :
    ∃ n : κ → ℕ, (∀ y, 1 ≤ n y) ∧
      ∑ y, wt ν t y * (2 * n y) = ν * ∑ x, (1 - ((ν : ℝ) + 1) * wt ν t x) := by
  have key : ∀ y, ∃ n : ℕ, ∑ x ∈ univ.erase y, ⟪t y, t x⟫ * (⟪t y, t x⟫ - 1) = 2 * n ∧ 1 ≤ n := by
    intro y
    have k : ∀ x, ∃ k : ℕ, x ≠ y → ⟪t y, t x⟫ * (⟪t y, t x⟫ - 1) = 2 * k := by
      intro x
      by_cases hxy : x = y
      · exact ⟨0, fun h => absurd hxy h⟩
      · obtain ⟨z, hz⟩ := h.int y x (Ne.symm hxy)
        obtain ⟨k, hk, k0⟩ := int_pred z
        refine ⟨k.toNat, fun _ => ?_⟩
        have : ((k.toNat : ℤ) : ℝ) = k := by rw [Int.toNat_of_nonneg k0]
        rw [Int.cast_natCast] at this
        rw [hz, this]; exact_mod_cast hk
    choose k hk using k
    refine ⟨∑ x ∈ univ.erase y, k x, ?_, ?_⟩
    · rw [Nat.cast_sum, mul_sum]
      exact sum_congr rfl fun x hx => hk x (ne_of_mem_erase hx)
    · obtain ⟨z, hz, h2, -⟩ := h.partner hν hx y
      have := hk z hz
      rw [real_inner_comm] at h2
      rw [this] at h2
      have : 1 ≤ k z := by
        have : (1 : ℝ) ≤ k z := by linarith
        exact_mod_cast this
      exact this.trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hz, mem_univ _⟩))
  choose n hn using key
  refine ⟨n, fun y => (hn y).2, ?_⟩
  rw [mul_sum, sum_congr rfl fun x _ => (hx x).symm]
  rw [sum_comm' (t' := univ) (s' := fun y => univ.erase y) (by simp [eq_comm])]
  refine sum_congr rfl fun y _ => ?_
  rw [← (hn y).1, mul_sum]

omit [DecidableEq κ] in
theorem Red.exc_full (h : Red ν m t ω) (hν : 0 < ν) (hc : Fintype.card κ = m * (ν + 1)) :
    ∑ x, (1 - ((ν : ℝ) + 1) * wt ν t x) = ((ν : ℝ) + 1) / ν := by
  have n0 : (0 : ℝ) < ν := by exact_mod_cast hν
  rw [h.exc_sum, hc]; push_cast; field_simp; ring

/-- No full group. -/
theorem Red.four (h : Red ν 4 t ω) [FiniteDimensional ℝ E] (hν : 4 ≤ ν) (hE : finrank ℝ E ≤ 5)
    (hc : Fintype.card κ = 4 * (ν + 1)) (hx : Exc ν t) : False := by
  have n4 : (4 : ℝ) ≤ ν := by exact_mod_cast hν
  have hn : 0 < ν := by omega
  have T := h.exc_full hn hc
  rcases le_or_gt ν 6 with h6 | h7
  · obtain ⟨n, n1, hs⟩ := h.count hn hx
    have : ∑ y, wt ν t y * 2 ≤ ∑ y, wt ν t y * (2 * n y) := by
      refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (h.wt_pos y).le
      have : (1 : ℝ) ≤ n y := by exact_mod_cast n1 y
      linarith
    rw [hs, T, ← sum_mul, h.mass, mul_div_cancel₀ _ (by positivity)] at this
    have i4 : 1 / (ν : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) n4
    have n6 : (ν : ℝ) ≤ 6 := by exact_mod_cast h6
    push_cast at this
    linarith
  · have n7 : (7 : ℝ) ≤ ν := by exact_mod_cast h7
    set L := univ.filter fun x => ⟪t x, t x⟫ < 7 / 5 with hL
    have hl' : (L.card : ℝ) ≤ 5 := by exact_mod_cast h.low_four hE
    have A := h.exc_compl hn (r := 7 / 5) (by norm_num) L (fun x hx => by
      by_contra hh; exact hx (mem_filter.mpr ⟨mem_univ _, not_le.mp hh⟩))
    have B : ∑ x ∈ Lᶜ, (1 - ((ν : ℝ) + 1) * wt ν t x) ≤ ∑ x, (1 - ((ν : ℝ) + 1) * wt ν t x) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => (h.exc_pos hn x).le
    have cc : (Fintype.card κ : ℝ) = 4 * ((ν : ℝ) + 1) := by exact_mod_cast hc
    have C : (4 * (ν : ℝ) - 1) * ((7 / 5 - 1) / ((ν : ℝ) + 7 / 5))
        ≤ ((Fintype.card κ : ℝ) - L.card) * ((7 / 5 - 1) / ((ν : ℝ) + 7 / 5)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have D : ((ν : ℝ) + 1) / ν < (4 * (ν : ℝ) - 1) * ((7 / 5 - 1) / ((ν : ℝ) + 7 / 5)) := by
      rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith

/-- One full group. -/
theorem Red.three (h : Red ν 3 t ω) [FiniteDimensional ℝ E] (hν : 5 ≤ ν) (hodd : Odd ν)
    (hE : finrank ℝ E ≤ 4) (hc : Fintype.card κ = 3 * (ν + 1)) (hx : Exc ν t) : False := by
  have n5 : (5 : ℝ) ≤ ν := by exact_mod_cast hν
  have hn : 0 < ν := by omega
  have T := h.exc_full hn hc
  set L := univ.filter fun x => ⟪t x, t x⟫ < 29 / 20 with hL
  have hl : L.card ≤ 4 := h.low le_rfl hE
  have hl' : (L.card : ℝ) ≤ 4 := by exact_mod_cast hl
  have hL' : ∀ x, x ∉ L → 29 / 20 ≤ ⟪t x, t x⟫ := fun x hx => by
    by_contra hh; exact hx (mem_filter.mpr ⟨mem_univ _, not_le.mp hh⟩)
  have A := h.exc_compl hn (r := 29 / 20) (by norm_num) L hL'
  have cc : (Fintype.card κ : ℝ) = 3 * ((ν : ℝ) + 1) := by exact_mod_cast hc
  -- one vector with a small weight
  have one : ∀ y : κ, ((Fintype.card κ : ℝ) - 5) * ((29 / 20 - 1) / ((ν : ℝ) + 29 / 20))
      + (1 - ((ν : ℝ) + 1) * wt ν t y) ≤ ((ν : ℝ) + 1) / ν := by
    intro y
    have A' := h.exc_compl hn (r := 29 / 20) (by norm_num) (insert y L)
      (fun x hx => hL' x fun hh => hx (mem_insert_of_mem hh))
    have c5 : ((insert y L).card : ℝ) ≤ 5 := by
      exact_mod_cast (card_insert_le y L).trans (by omega)
    have C : ((Fintype.card κ : ℝ) - 5) * ((29 / 20 - 1) / ((ν : ℝ) + 29 / 20))
        ≤ ((Fintype.card κ : ℝ) - (insert y L).card) * ((29 / 20 - 1) / ((ν : ℝ) + 29 / 20)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have : ∑ x ∈ (insert y L)ᶜ, (1 - ((ν : ℝ) + 1) * wt ν t x) + (1 - ((ν : ℝ) + 1) * wt ν t y)
        ≤ ((ν : ℝ) + 1) / ν := by
      rw [← T, ← sum_compl_add_sum (insert y L), add_le_add_iff_left]
      exact single_le_sum (f := fun x => 1 - ((ν : ℝ) + 1) * wt ν t x)
        (fun x _ => (h.exc_pos hn x).le) (mem_insert_self y L)
    linarith
  rcases (by omega : ν = 5 ∨ ν = 6 ∨ ν = 7 ∨ ν = 8 ∨ 9 ≤ ν) with h5 | h5 | h5 | h5 | h9
  · -- `ν = 5`
    subst h5
    have big : ∀ y, 1 / 10 < wt 5 t y := by
      intro y
      have := one y
      rw [cc] at this
      by_contra hh
      norm_num at this hh
      linarith
    have small : ∀ y, wt 5 t y < 1 / 6 := by
      intro y
      have := h.exc_pos hn y
      norm_num at this ⊢; linarith
    obtain ⟨n, n1, hs⟩ := h.count hn hx
    rw [T] at hs
    have M := h.mass
    have e : ∑ y, wt 5 t y * (((n y - 1 : ℕ)) : ℝ) = 1 / 5 := by
      have : ∀ y, wt 5 t y * (((n y - 1 : ℕ)) : ℝ) = wt 5 t y * (2 * n y) / 2 - wt 5 t y := by
        intro y; rw [Nat.cast_sub (n1 y)]; push_cast; ring
      rw [sum_congr rfl fun y _ => this y, sum_sub_distrib, ← sum_div, hs, M]; norm_num
    rcases (by omega : ∑ y, (n y - 1) = 0 ∨ ∑ y, (n y - 1) = 1 ∨ 2 ≤ ∑ y, (n y - 1)) with k | k | k
    · have : ∀ y ∈ (univ : Finset κ), wt 5 t y * (((n y - 1 : ℕ)) : ℝ) = 0 := by
        intro y hy; rw [sum_eq_zero_iff.mp k y hy]; simp
      rw [sum_eq_zero this] at e; norm_num at e
    · have : ∑ y, wt 5 t y * (((n y - 1 : ℕ)) : ℝ) ≤ ∑ y, 1 / 6 * (((n y - 1 : ℕ)) : ℝ) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (small y).le (by positivity)
      rw [← mul_sum, ← Nat.cast_sum, k, e] at this; norm_num at this
    · have : ∑ y, 1 / 10 * (((n y - 1 : ℕ)) : ℝ) < ∑ y, wt 5 t y * (((n y - 1 : ℕ)) : ℝ) := by
        obtain ⟨y, hy, hy'⟩ : ∃ y ∈ (univ : Finset κ), n y - 1 ≠ 0 := by
          by_contra hh; push Not at hh
          rw [sum_eq_zero hh] at k; omega
        refine sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_right (big y).le (by positivity))
          ⟨y, hy, mul_lt_mul_of_pos_right (big y) ?_⟩
        exact_mod_cast Nat.pos_of_ne_zero hy'
      rw [← mul_sum, ← Nat.cast_sum, e] at this
      have k' : (2 : ℝ) ≤ ((∑ y, (n y - 1) : ℕ) : ℝ) := by exact_mod_cast k
      linarith
  · subst h5; exact absurd hodd (by decide)
  · -- `ν = 7`
    subst h5
    have big : ∀ y, 1 / 10 < wt 7 t y := by
      intro y
      have := one y
      rw [cc] at this
      by_contra hh
      norm_num at this hh
      linarith
    have lowL : ∀ x ∈ L, 1 / 35 ≤ 1 - (((7 : ℕ) : ℝ) + 1) * wt 7 t x := by
      intro x _
      obtain ⟨y, -, -, hy⟩ := h.partner hn hx x
      have := big y
      push_cast at hy ⊢; linarith
    have := sum_le_sum lowL
    rw [sum_const, nsmul_eq_mul] at this
    rw [← sum_compl_add_sum L, ] at T
    rw [cc] at A
    norm_num at A T this
    linarith
  · subst h5; exact absurd hodd (by decide)
  · have n9 : (9 : ℝ) ≤ ν := by exact_mod_cast h9
    have B : ∑ x ∈ Lᶜ, (1 - ((ν : ℝ) + 1) * wt ν t x) ≤ ∑ x, (1 - ((ν : ℝ) + 1) * wt ν t x) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => (h.exc_pos hn x).le
    have C : (3 * (ν : ℝ) - 1) * ((29 / 20 - 1) / ((ν : ℝ) + 29 / 20))
        ≤ ((Fintype.card κ : ℝ) - L.card) * ((29 / 20 - 1) / ((ν : ℝ) + 29 / 20)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have D : ((ν : ℝ) + 1) / ν < (3 * (ν : ℝ) - 1) * ((29 / 20 - 1) / ((ν : ℝ) + 29 / 20)) := by
      rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith

/-- Two full groups. -/
theorem Red.two (h : Red ν 2 t ω) [FiniteDimensional ℝ E] (hν : 5 ≤ ν) (hodd : Odd ν)
    (hE : finrank ℝ E ≤ 3) (hc : Fintype.card κ = 2 * (ν + 1)) (hx : Exc ν t) : False := by
  have n5 : (5 : ℝ) ≤ ν := by exact_mod_cast hν
  have hn : 0 < ν := by omega
  have T := h.exc_full hn hc
  have i5 : 1 / (ν : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) n5
  have i0 : 0 < 1 / (ν : ℝ) := by positivity
  have cc : (Fintype.card κ : ℝ) = 2 * ((ν : ℝ) + 1) := by exact_mod_cast hc
  set H := univ.filter fun x => ⟪t x, t x⟫ < 2 with hH
  have H5 : H.card ≤ 5 := planar_card hE t ω H (by rw [h.norm]; push_cast; linarith)
    (by rw [h.norm]; push_cast; linarith) (fun x _ => h.one x) (fun x _ y _ => h.int x y)
    (fun x _ => h.big x) (fun x hx => (mem_filter.mp hx).2)
  have hH' : ∀ x, x ∉ H → 2 ≤ ⟪t x, t x⟫ := fun x hx => by
    by_contra hh; exact hx (mem_filter.mpr ⟨mem_univ _, not_le.mp hh⟩)
  have A := h.exc_compl hn (r := 2) (by norm_num) H hH'
  have H5' : (H.card : ℝ) ≤ 5 := by exact_mod_cast H5
  rcases (by omega : ν = 5 ∨ ν = 6 ∨ 7 ≤ ν) with h5 | h5 | h7
  · subst h5
    set L := univ.filter fun x => ⟪t x, t x⟫ < 3 / 2 with hL
    have L3 : L.card ≤ 3 := h.low_two hE
    have L3' : (L.card : ℝ) ≤ 3 := by exact_mod_cast L3
    have sub : L ⊆ H := by
      intro x hx
      have := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _, by linarith⟩
    have hL' : ∀ x ∈ H \ L, 1 / 13 ≤ 1 - (((5 : ℕ) : ℝ) + 1) * wt 5 t x := fun x hx => by
      have : 3 / 2 ≤ ⟪t x, t x⟫ := by
        by_contra hh
        exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, not_le.mp hh⟩)
      have := h.exc_ge hn (r := 3 / 2) (by norm_num) this
      norm_num at this ⊢; linarith
    have B := sum_le_sum hL'
    rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)] at B
    have T' := T
    rw [← sum_compl_add_sum H, ← sum_sdiff sub] at T'
    have Lp : 0 ≤ ∑ x ∈ L, (1 - (((5 : ℕ) : ℝ) + 1) * wt 5 t x) :=
      sum_nonneg fun x _ => (h.exc_pos hn x).le
    rw [cc] at A
    norm_num at A B T' Lp
    -- all five vectors, three of them shorter
    have h5 : H.card = 5 := by
      by_contra hh
      have : (H.card : ℝ) ≤ 4 := by exact_mod_cast (by omega : H.card ≤ 4)
      linarith
    have l3 : L.card = 3 := by
      by_contra hh
      have : (L.card : ℝ) ≤ 2 := by exact_mod_cast (by omega : L.card ≤ 2)
      rw [h5] at A B
      norm_num at A B
      linarith
    obtain ⟨x, hxL⟩ := card_pos.mp (by omega : 0 < L.card)
    obtain ⟨y, hyx, hy2, hy⟩ := h.partner hn hx x
    have hyH : y ∉ H := by
      intro hh
      have := prod_cases (W := 2) (r := 2) (by norm_num) (h.one y) (h.one x)
        (by rw [h.norm]; push_cast; linarith) (h.int y x hyx) le_rfl (by norm_num) (h.big y)
        (h.big x) (mem_filter.mp hh).2 (mem_filter.mp (sub hxL)).2
      rcases this with e | e <;> rw [e] at hy2 <;> norm_num at hy2
    have wy : wt 5 t y ≤ 1 / 7 := by
      have := h.exc_ge hn (r := 2) (by norm_num) (hH' y hyH)
      norm_num at this ⊢; linarith
    have A' := h.exc_compl hn (r := 2) (by norm_num) (insert y H)
      (fun x hx => hH' x fun hh => hx (mem_insert_of_mem hh))
    rw [cc, card_insert_of_notMem hyH, h5] at A'
    have T2 := T
    rw [← sum_compl_add_sum (insert y H), sum_insert hyH, ← sum_sdiff sub] at T2
    have Lx := single_le_sum (f := fun x => 1 - (((5 : ℕ) : ℝ) + 1) * wt 5 t x)
        (fun x _ => (h.exc_pos hn x).le) hxL
    rw [h5, l3] at B
    norm_num at A' T2 Lx hy B
    linarith
  · subst h5; exact absurd hodd (by decide)
  · have n7 : (7 : ℝ) ≤ ν := by exact_mod_cast h7
    have B : ∑ x ∈ Hᶜ, (1 - ((ν : ℝ) + 1) * wt ν t x) ≤ ∑ x, (1 - ((ν : ℝ) + 1) * wt ν t x) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => (h.exc_pos hn x).le
    have C : (2 * (ν : ℝ) - 3) * ((2 - 1) / ((ν : ℝ) + 2))
        ≤ ((Fintype.card κ : ℝ) - H.card) * ((2 - 1) / ((ν : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have D : ((ν : ℝ) + 1) / ν < (2 * (ν : ℝ) - 3) * ((2 - 1) / ((ν : ℝ) + 2)) := by
      rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith

omit [DecidableEq κ] in
/-- Three full groups: there are at least `ν + 1` other vectors. -/
theorem Red.one_card (h : Red ν 1 t ω) (hν : 4 ≤ ν) : ν + 1 ≤ Fintype.card κ := by
  have n4 : (4 : ℝ) ≤ ν := by exact_mod_cast hν
  have hn : 0 < ν := by omega
  have nz : (ν : ℝ) ≠ 0 := by positivity
  have nz1 : (ν : ℝ) - 1 ≠ 0 := by linarith
  have W : ⟪ω, ω⟫ = ((ν : ℝ) - 1) / ν := by rw [h.norm]; push_cast; field_simp
  have Wp : 0 < ((ν : ℝ) - 1) / ν := div_pos (by linarith) (by linarith)
  -- the vector `t x - ω / |ω|²`
  have key : ∀ x, ⟪t x - ((ν : ℝ) / (ν - 1)) • ω, t x - ((ν : ℝ) / (ν - 1)) • ω⟫
      = ⟪t x, t x⟫ - (ν : ℝ) / (ν - 1) := by
    intro x
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      h.one x, real_inner_comm (t x) ω, W]
    field_simp; ring
  have low : ∀ x, (ν : ℝ) / (ν - 1) < ⟪t x, t x⟫ ∨ t x = ((ν : ℝ) / (ν - 1)) • ω := by
    intro x
    have p : 0 ≤ ⟪t x, t x⟫ - (ν : ℝ) / (ν - 1) := by rw [← key x]; exact real_inner_self_nonneg
    rcases eq_or_lt_of_le p with e | e
    · right
      rw [← key x] at e
      exact sub_eq_zero.mp (inner_self_eq_zero.mp e.symm)
    · left; linarith
  have d : (ν : ℝ) + ν / (ν - 1) = (ν : ℝ) ^ 2 / (ν - 1) := by field_simp; ring
  have le : ∀ x, wt ν t x ≤ ((ν : ℝ) - 1) / ν ^ 2 := by
    intro x
    have p : 0 ≤ ⟪t x, t x⟫ - (ν : ℝ) / (ν - 1) := by rw [← key x]; exact real_inner_self_nonneg
    have : ((ν : ℝ) - 1) / ν ^ 2 = 1 / ((ν : ℝ) + ν / (ν - 1)) := by rw [d, one_div_div]
    rw [this, wt]
    exact one_div_le_one_div_of_le (add_pos (by linarith) (div_pos (by linarith) (by linarith)))
      (by linarith)
  have M := h.mass
  push_cast at M
  by_contra hc
  have hc' : Fintype.card κ ≤ ν := by omega
  have hcr : (Fintype.card κ : ℝ) ≤ ν := by exact_mod_cast hc'
  have up : ∑ x, wt ν t x ≤ ∑ _x : κ, ((ν : ℝ) - 1) / ν ^ 2 := sum_le_sum fun x _ => le x
  have e1 : (ν : ℝ) * (((ν : ℝ) - 1) / ν ^ 2) = 1 - 1 / ν := by field_simp
  have qp : 0 < ((ν : ℝ) - 1) / ν ^ 2 := div_pos (by linarith) (by positivity)
  have ex : ∀ x, t x = ((ν : ℝ) / (ν - 1)) • ω := by
    intro x
    refine (low x).resolve_left fun hlt => ?_
    have : wt ν t x < ((ν : ℝ) - 1) / ν ^ 2 := by
      have : ((ν : ℝ) - 1) / ν ^ 2 = 1 / ((ν : ℝ) + ν / (ν - 1)) := by rw [d, one_div_div]
      rw [this, wt]
      exact one_div_lt_one_div_of_lt (add_pos (by linarith) (div_pos (by linarith) (by linarith)))
        (by linarith)
    have := sum_lt_sum (s := univ) (fun x _ => le x) ⟨x, mem_univ _, this⟩
    rw [M, sum_const, nsmul_eq_mul, card_univ, ← e1] at this
    have := lt_of_mul_lt_mul_right this qp.le
    linarith
  have two : 1 < Fintype.card κ := by
    by_contra hh
    have h1 : (Fintype.card κ : ℝ) ≤ 1 := by exact_mod_cast (by omega : Fintype.card κ ≤ 1)
    rw [M, sum_const, nsmul_eq_mul, card_univ, ← e1] at up
    have := le_of_mul_le_mul_right up qp
    linarith
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp two
  obtain ⟨z, hz⟩ := h.int x y hxy
  rw [ex x, ex y, real_inner_smul_left, real_inner_smul_right, W] at hz
  have : (ν : ℝ) = z * (ν - 1) := by rw [← hz]; field_simp
  have : ((ν : ℤ) - 1) * (z - 1) = 1 := by
    have : ((ν : ℝ) - 1) * (z - 1) = 1 := by linear_combination -this
    exact_mod_cast this
  have := Int.le_of_dvd one_pos ⟨_, this.symm⟩
  omega

/-- Three full groups. -/
theorem Red.one_false (h : Red ν 1 t ω) [FiniteDimensional ℝ E] (hν : 5 ≤ ν) (hodd : Odd ν)
    (hE : finrank ℝ E ≤ 2) (hc : Fintype.card κ = ν + 1)
    (mean : ∀ v : E, ∑ x, ⟪v, t x⟫ * wt ν t x = ⟪v, ω⟫) : False := by
  have n5 : (5 : ℝ) ≤ ν := by exact_mod_cast hν
  have nz : (ν : ℝ) ≠ 0 := by positivity
  have nz1 : (ν : ℝ) - 1 ≠ 0 := by linarith
  have W : ⟪ω, ω⟫ = ((ν : ℝ) - 1) / ν := by rw [h.norm]; push_cast; field_simp
  have Wp : 0 < ((ν : ℝ) - 1) / ν := div_pos (by linarith) (by linarith)
  have ω0 : ω ≠ 0 := by rintro rfl; rw [inner_zero_left] at W; linarith
  -- the line orthogonal to `ω`
  have fr : finrank ℝ (Submodule.span ℝ {ω})ᗮ ≤ 1 := by
    have := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {ω})
    rw [finrank_span_singleton ω0] at this
    omega
  obtain ⟨f, hf⟩ := finrank_le_one_iff.mp fr
  have fω : ⟪(f : E), ω⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp f.2
  have dir : ∀ x, ∃ c : ℝ, t x = ((ν : ℝ) / (ν - 1)) • ω + c • (f : E) := by
    intro x
    have : t x - ((ν : ℝ) / (ν - 1)) • ω ∈ (Submodule.span ℝ {ω})ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        real_inner_smul_right, W, real_inner_comm, h.one x]
      field_simp; ring
    obtain ⟨c, hc⟩ := hf ⟨_, this⟩
    refine ⟨c, ?_⟩
    have := congrArg Subtype.val hc
    simp only [Submodule.coe_smul] at this
    rw [this]; abel
  choose c hc' using dir
  have pr : ∀ x y, ⟪t x, t y⟫ = (ν : ℝ) / (ν - 1) + c x * c y * ⟪(f : E), f⟫ := by
    intro x y
    rw [hc' x, hc' y]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, fω,
      real_inner_comm (f : E) ω, W]
    field_simp; ring
  set φ : ℝ := Real.sqrt (((ν : ℝ) - 1) * ⟪(f : E), f⟫) with hφ
  have φ2 : φ ^ 2 = ((ν : ℝ) - 1) * ⟪(f : E), f⟫ :=
    Real.sq_sqrt (mul_nonneg (by linarith) real_inner_self_nonneg)
  have q : ∀ x, wt ν t x = ((ν : ℝ) - 1) / ((ν : ℝ) ^ 2 + (φ * c x) ^ 2) := by
    intro x
    have a : 0 < (ν : ℝ) + ⟪t x, t x⟫ := by linarith [h.big x]
    rw [wt, div_eq_div_iff a.ne' (by positivity), mul_pow, φ2, pr x x]
    field_simp; ring
  have M := h.mass
  push_cast at M
  refine line_false hν hodd hc (fun x => φ * c x) ?_ ?_ ?_
  · intro x y hxy
    obtain ⟨z, hz⟩ := h.int x y hxy
    refine ⟨z - 1, ?_⟩
    have e : φ * c x * (φ * c y) = φ ^ 2 * (c x * c y) := by ring
    rw [e, φ2]
    have := pr x y
    rw [hz] at this
    push_cast
    rw [this]; field_simp; ring
  · have e : ∀ x, (φ * c x) ^ 2 / ((ν : ℝ) ^ 2 + (φ * c x) ^ 2)
        = 1 - (ν : ℝ) ^ 2 / (ν - 1) * wt ν t x := by
      intro x; rw [q x]
      have : (ν : ℝ) ^ 2 + (φ * c x) ^ 2 ≠ 0 := by positivity
      field_simp; ring
    rw [sum_congr rfl fun x _ => e x, sum_sub_distrib, ← mul_sum, M, sum_const, card_univ, hc]
    simp; field_simp; ring
  · have m := mean f
    rw [fω] at m
    have e : ∀ x, ⟪(f : E), t x⟫ = c x * ⟪(f : E), f⟫ := by
      intro x
      rw [hc' x, inner_add_right, real_inner_smul_right, real_inner_smul_right, fω]; ring
    have : ∀ x, φ * (φ * c x / ((ν : ℝ) ^ 2 + (φ * c x) ^ 2)) = ⟪(f : E), t x⟫ * wt ν t x := by
      intro x
      rw [e x, q x]
      have : φ * (φ * c x / ((ν : ℝ) ^ 2 + (φ * c x) ^ 2))
        = φ ^ 2 * c x / ((ν : ℝ) ^ 2 + (φ * c x) ^ 2) := by ring
      rw [this, φ2]; ring
    have z : φ * ∑ x, φ * c x / ((ν : ℝ) ^ 2 + (φ * c x) ^ 2) = 0 := by
      rw [mul_sum, sum_congr rfl fun x _ => this x, m]
    rcases mul_eq_zero.mp z with h0 | h0
    · simp [h0]
    · exact h0

end PVGEight
