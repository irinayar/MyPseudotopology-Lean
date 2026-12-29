import LeanCheck.PVGEightTwoModFour
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
# The block structure of a law with `n + 8` patterns

Let `n = 4 m + 2` with `m ≥ 4`, and suppose that a law with all pair correlations `-1 / (n - 1)`
uses exactly `n + 8` patterns. Then the sites fall into blocks with `m - 1` sites, and the
product of two columns is `2` inside a block and `-2` between the blocks.
-/

open Finset

namespace PVGEight

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s : Finset (V → ℤ)} {p : (V → ℤ) → ℝ}

/-- The product of the columns of two sites. -/
def gram (s : Finset (V → ℤ)) (i j : V) : ℤ := ∑ x ∈ s, x i * x j

omit [Fintype V] [DecidableEq V] in
theorem gram_comm (i j : V) : gram s i j = gram s j i :=
  sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq V] in
theorem IsPairLaw.gram_agree (h : IsPairLaw s p) (i j : V) :
    2 * ((agree s i j).card : ℤ) = s.card + gram s i j := by
  rw [agree, card_filter, gram, card_eq_sum_ones]; push_cast
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rcases h.sign x hx i with h1 | h1 <;> rcases h.sign x hx j with h2 | h2 <;> simp [h1, h2]

omit [DecidableEq V] in
theorem IsPairLaw.gram_self (h : IsPairLaw s p) (i : V) : gram s i i = s.card := by
  rw [gram, card_eq_sum_ones]; push_cast
  refine sum_congr rfl fun x hx => ?_
  rcases h.sign x hx i with h1 | h1 <;> simp [h1]

theorem IsPairLaw.gram_row (h : IsPairLaw s p) (hV : 2 ≤ Fintype.card V) (i : V) :
    ∑ j, gram s i j = 0 := by
  simp only [gram]
  rw [sum_comm]
  refine sum_eq_zero fun x hx => ?_
  rw [← mul_sum, h.balanced hV hx, mul_zero]

omit [DecidableEq V] in
theorem IsPairLaw.gram_triple (h : IsPairLaw s p) (i j k : V) :
    (4 : ℤ) ∣ gram s i j + gram s j k + gram s i k + s.card := by
  have : gram s i j + gram s j k + gram s i k + s.card
      = ∑ x ∈ s, (x i * x j + x j * x k + x i * x k + 1) := by
    simp only [sum_add_distrib, gram, card_eq_sum_ones]; push_cast; ring
  rw [this]
  refine dvd_sum fun x hx => ?_
  rcases h.sign x hx i with h1 | h1 <;> rcases h.sign x hx j with h2 | h2 <;>
    rcases h.sign x hx k with h3 | h3 <;> simp [h1, h2, h3]

theorem IsPairLaw.gram_low (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) (hs : s.card = 4 * m + 10) {i j : V} (hij : i ≠ j) : -2 ≤ gram s i j := by
  have := h.agree_card (by omega) (by omega) hij
  have := h.gram_agree i j
  omega

/-- For `n + 8` patterns the products are `2` modulo `4`. -/
theorem IsPairLaw.gram_mod (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) (hs : s.card = 4 * m + 10) {i j : V} (hij : i ≠ j) :
    (4 : ℤ) ∣ gram s i j + 2 := by
  by_contra hc
  have e := h.gram_agree i j
  have l := h.gram_low hm m4 hs hij
  have hK : ((univ.erase i).erase j).card = 4 * m := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), card_erase_of_mem (mem_univ i),
      card_univ]; omega
  have r : ∑ k, (gram s i k + gram s j k) = 0 := by
    rw [sum_add_distrib, h.gram_row (by omega), h.gram_row (by omega), add_zero]
  rw [← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), h.gram_self, h.gram_self,
    gram_comm j i] at r
  have low : ∑ k ∈ (univ.erase i).erase j, (-2 : ℤ)
      ≤ ∑ k ∈ (univ.erase i).erase j, (gram s i k + gram s j k) := by
    refine sum_le_sum fun k hk => ?_
    have hk1 := (mem_erase.mp hk).1
    have hk2 := (mem_erase.mp (mem_erase.mp hk).2).1
    have := h.gram_triple i j k
    have := h.gram_low hm m4 hs (Ne.symm hk1)
    have := h.gram_low hm m4 hs (Ne.symm hk2)
    omega
  rw [sum_const, hK] at low
  simp only [nsmul_eq_mul] at low; push_cast at low
  omega

/-- The defect of a pattern: `1 - p x / M`, where `M` is the largest possible probability. -/
noncomputable def qw (m : ℕ) (p : (V → ℤ) → ℝ) (x : V → ℤ) : ℝ :=
  1 - p x * ((4 * m + 1) * (m + 1) / m)

theorem IsPairLaw.qw_nonneg (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) {x : V → ℤ} (hx : x ∈ s) : 0 ≤ qw m p x := by
  have := h.atom (by omega) (by omega) hx
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [hm] at this; push_cast at this
  have e : p x * ((4 * m + 1) * (m + 1) / m) = p x * ((4 * m + 1) * (m + 1)) / m := by ring
  rw [qw, e, sub_nonneg, div_le_one m0]
  linarith

/-- The products of the columns with the weights `qw`. -/
noncomputable def bf (s : Finset (V → ℤ)) (m : ℕ) (p : (V → ℤ) → ℝ) (i j : V) : ℝ :=
  ∑ x ∈ s, qw m p x * ((x i : ℝ) * x j)

omit [Fintype V] [DecidableEq V] in
theorem bf_comm (m : ℕ) (i j : V) : bf s m p i j = bf s m p j i :=
  sum_congr rfl fun x _ => by ring

omit [DecidableEq V] in
theorem IsPairLaw.bf_eq (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) {i j : V} (hij : i ≠ j) : bf s m p i j = gram s i j + 1 + 1 / m := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have e : bf s m p i j = gram s i j
      - (4 * m + 1) * (m + 1) / m * ∑ x ∈ s, p x * ((x i : ℝ) * (x j : ℝ)) := by
    rw [bf, gram, mul_sum]; push_cast; rw [← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by rw [qw]; ring
  rw [e, h.corr i j hij, hm]; push_cast
  have : (4 * (m : ℝ) + 2 - 1) ≠ 0 := by linarith
  field_simp; ring

omit [DecidableEq V] in
theorem IsPairLaw.bf_self (h : IsPairLaw s p) {m : ℕ} (m4 : 4 ≤ m)
    (hs : s.card = 4 * m + 10) (i : V) : bf s m p i i = 5 - 1 / m := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have e : bf s m p i i = s.card - (4 * m + 1) * (m + 1) / m * ∑ x ∈ s, p x := by
    rw [bf, card_eq_sum_ones, mul_sum]; push_cast; rw [← sum_sub_distrib]
    refine sum_congr rfl fun x hx => ?_
    rcases h.sign x hx i with h1 | h1 <;> simp [h1, qw] <;> ring
  rw [e, h.total, hs]; push_cast
  field_simp; ring

/-- The quadratic form on four sites. -/
theorem IsPairLaw.four (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) (hs : s.card = 4 * m + 10) (i j k l : V) (a b c d : ℝ) :
    0 ≤ (5 - 1 / m) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + 2 * (a * b * bf s m p i j
      + a * c * bf s m p i k + a * d * bf s m p i l + b * c * bf s m p j k + b * d * bf s m p j l
      + c * d * bf s m p k l) := by
  have e : ∑ x ∈ s, qw m p x * (a * x i + b * x j + c * x k + d * x l) ^ 2
      = (a ^ 2 * bf s m p i i + b ^ 2 * bf s m p j j + c ^ 2 * bf s m p k k + d ^ 2 * bf s m p l l)
        + 2 * (a * b * bf s m p i j
      + a * c * bf s m p i k + a * d * bf s m p i l + b * c * bf s m p j k + b * d * bf s m p j l
      + c * d * bf s m p k l) := by
    simp only [bf, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have nn : 0 ≤ ∑ x ∈ s, qw m p x * (a * x i + b * x j + c * x k + d * x l) ^ 2 :=
    sum_nonneg fun x hx => mul_nonneg (h.qw_nonneg hm m4 hx) (sq_nonneg _)
  rw [e] at nn
  simp only [h.bf_self m4 hs] at nn
  linarith

/-- The products are `2` or `-2`. -/
theorem IsPairLaw.gram_two (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) (hs : s.card = 4 * m + 10) {i j : V} (hij : i ≠ j) :
    gram s i j = 2 ∨ gram s i j = -2 := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have e0 : (0 : ℝ) < 1 / m := by positivity
  have f := h.four hm m4 hs i j i i 1 (-1) 0 0
  rw [h.bf_eq hm m4 hij] at f
  have : (gram s i j : ℝ) < 6 := by nlinarith
  have : gram s i j < 6 := by exact_mod_cast this
  have := h.gram_low hm m4 hs hij
  have := h.gram_mod hm m4 hs hij
  omega

/-- The block of a site. -/
def bl (s : Finset (V → ℤ)) (i : V) : Finset V := univ.filter fun j => gram s i j ≠ -2

omit [DecidableEq V] in
theorem mem_bl {i j : V} : j ∈ bl s i ↔ gram s i j ≠ -2 := by simp [bl]

omit [DecidableEq V] in
theorem IsPairLaw.self_mem_bl (h : IsPairLaw s p) (i : V) : i ∈ bl s i := by
  rw [mem_bl, h.gram_self]; omega

theorem IsPairLaw.bl_card (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) (hs : s.card = 4 * m + 10) (i : V) : (bl s i).card = m - 1 := by
  have r := h.gram_row (by omega) i
  have e : ∀ j, gram s i j = (if j = i then (4 * m + 8 : ℤ) else 0)
      + ((if gram s i j ≠ -2 then 4 else 0) - 2) := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [h.gram_self, hs]
      rw [ite_eq_left rfl, ite_eq_left (by omega)]; push_cast; ring
    · rcases h.gram_two hm m4 hs (Ne.symm hj) with g | g <;> simp [g, hj]
  rw [sum_congr rfl fun j _ => e j, sum_add_distrib, sum_sub_distrib, sum_ite_eq',
    ite_eq_left (mem_univ _), ← sum_filter, sum_const, sum_const, card_univ, hm] at r
  change _ + (((bl s i).card • (4 : ℤ)) - _) = 0 at r
  simp only [nsmul_eq_mul] at r; push_cast at r
  omega

/-- Two sites of one block have the same block. -/
theorem IsPairLaw.bl_eq (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) (hs : s.card = 4 * m + 10) {a b : V} (hab : b ∈ bl s a) : bl s a = bl s b := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have e0 : (0 : ℝ) < 1 / m := by positivity
  by_cases ne : a = b
  · rw [ne]
  have cab := h.bl_card hm m4 hs a
  have cba := h.bl_card hm m4 hs b
  by_contra hne
  have n1 : ¬ bl s a ⊆ bl s b := fun hc => hne (eq_of_subset_of_card_le hc (by omega))
  have n2 : ¬ bl s b ⊆ bl s a := fun hc => hne (eq_of_subset_of_card_le hc (by omega)).symm
  obtain ⟨a', ha1, ha2⟩ := not_subset.mp n1
  obtain ⟨b', hb1, hb2⟩ := not_subset.mp n2
  rw [mem_bl] at hab ha1 hb1
  rw [mem_bl, not_not] at ha2 hb2
  have gab := (h.gram_two hm m4 hs ne).resolve_right hab
  have x1 : a' ≠ a := by rintro rfl; rw [gram_comm] at ha2; exact hab ha2
  have x2 : a' ≠ b := by rintro rfl; rw [h.gram_self] at ha2; omega
  have x3 : b' ≠ b := by rintro rfl; exact hab hb2
  have x4 : b' ≠ a := by rintro rfl; rw [h.gram_self] at hb2; omega
  have x5 : a' ≠ b' := by rintro rfl; exact ha1 hb2
  have g1 := (h.gram_two hm m4 hs x1.symm).resolve_right ha1
  have g2 := (h.gram_two hm m4 hs x3.symm).resolve_right hb1
  have f1 := h.four hm m4 hs a' a b b' (-1) 2 (-2) 1
  have f2 := h.four hm m4 hs a' a b b' (-1) 1 (-1) 1
  rw [h.bf_eq hm m4 x1, h.bf_eq hm m4 x2, h.bf_eq hm m4 x5, h.bf_eq hm m4 ne,
    h.bf_eq hm m4 x4.symm, h.bf_eq hm m4 x3.symm, gram_comm a' a, gram_comm a' b, g1, g2, gab, ha2,
    hb2] at f1 f2
  rcases h.gram_two hm m4 hs x5 with g | g <;> rw [g] at f1 f2 <;> push_cast at f1 f2 <;> linarith

/-- The set of all blocks. -/
def blocks (s : Finset (V → ℤ)) : Finset (Finset V) := univ.image (bl s)

theorem IsPairLaw.eq_bl (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) (hs : s.card = 4 * m + 10) {b : Finset V} (hb : b ∈ blocks s) {i : V}
    (hi : i ∈ b) : b = bl s i := by
  obtain ⟨j, _, rfl⟩ := mem_image.mp hb
  exact h.bl_eq hm m4 hs hi

/-- A sum over all sites is a sum over the blocks. -/
theorem IsPairLaw.sum_blocks (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) (hs : s.card = 4 * m + 10) {R : Type*} [AddCommMonoid R] (g : V → R) :
    ∑ b ∈ blocks s, ∑ i ∈ b, g i = ∑ i, g i := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := blocks s) (g := bl s)
    fun i hi => mem_image_of_mem _ hi]
  refine sum_congr rfl fun b hb => sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun hi => (h.eq_bl hm m4 hs hb hi).symm, fun hi => hi ▸ h.self_mem_bl i⟩

theorem IsPairLaw.blocks_card (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) (hs : s.card = 4 * m + 10) : (blocks s).card * (m - 1) = 4 * m + 2 := by
  have e := h.sum_blocks hm m4 hs (fun _ => 1)
  simp only [← card_eq_sum_ones] at e
  rw [card_univ, hm] at e
  rw [← e, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨j, _, rfl⟩ := mem_image.mp hb
  exact (h.bl_card hm m4 hs j).symm

/-- Only `18` and `30` sites are left. -/
theorem IsPairLaw.sites (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) (hs : s.card = 4 * m + 10) : m = 4 ∨ m = 7 := by
  have e := h.blocks_card hm m4 hs
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at e
  have d : t ∣ 6 := by
    refine (Nat.dvd_add_right (Dvd.intro_left 4 rfl : t ∣ 4 * t)).mp ?_
    exact ⟨(blocks s).card, by linarith⟩
  have := Nat.le_of_dvd (by norm_num) d
  interval_cases t <;> omega

end PVGEight
