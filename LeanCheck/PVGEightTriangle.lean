import LeanCheck.PVGEightPlusNine

/-!
# The structure of a law with `n + 10` patterns

Let `n = 4 m + 2` with `m ≥ 4`, and suppose that a law with all pair correlations `-1 / (n - 1)`
uses exactly `n + 10` patterns. Then the sites fall into two parts, given by signs `c i`, and the
product of the columns of two different sites is `4 S i j + c i * c j - 1` with `S i j` in
`{-1, 0, 1}`, and `S i j ≥ 0` between the parts. Two sites are joined if `S i j = -1` in the same
part or `S i j = 1` in different parts. No three sites are joined pairwise.
-/

open Finset

namespace PVGEight

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s : Finset (V → ℤ)} {p : (V → ℤ) → ℝ}

/-- For `n + 10` patterns the products of two columns are at least `-4`. -/
theorem IsPairLaw.gram_low_ten (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) (hs : s.card = 4 * m + 12) {i j : V} (hij : i ≠ j) : -4 ≤ gram s i j := by
  have := h.agree_card (by omega) (by omega) hij
  have := h.gram_agree i j
  omega

omit [DecidableEq V] in
theorem IsPairLaw.bf_self_ten (h : IsPairLaw s p) {m : ℕ} (m4 : 4 ≤ m)
    (hs : s.card = 4 * m + 12) (i : V) : bf s m p i i = 7 - 1 / m := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have e : bf s m p i i = s.card - (4 * m + 1) * (m + 1) / m * ∑ x ∈ s, p x := by
    rw [bf, card_eq_sum_ones, mul_sum]; push_cast; rw [← sum_sub_distrib]
    refine sum_congr rfl fun x hx => ?_
    rcases h.sign x hx i with h1 | h1 <;> simp [h1, qw] <;> ring
  rw [e, h.total, hs]; push_cast
  field_simp; ring

/-- For `n + 10` patterns the products of two columns are at most `4`. -/
theorem IsPairLaw.gram_high_ten (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) (hs : s.card = 4 * m + 12) {i j : V} (hij : i ≠ j) : gram s i j ≤ 4 := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have e0 : (0 : ℝ) < 1 / m := by positivity
  have le : bf s m p i j ≤ bf s m p i i := by
    refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (h.qw_nonneg hm m4 hx)
    rcases h.sign x hx i with h1 | h1 <;> rcases h.sign x hx j with h2 | h2 <;>
      simp [h1, h2]
  rw [h.bf_eq hm m4 hij, h.bf_self_ten m4 hs] at le
  have : (gram s i j : ℝ) < 6 := by linarith
  have : gram s i j < 6 := by exact_mod_cast this
  have := h.gram_agree i j
  omega

/-- For signs `a, b`, the weight of the patterns with `x i = a * x j = b * x k`, multiplied by `4`,
is not negative. -/
theorem IsPairLaw.budget (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) (hs : s.card = 4 * m + 12) {i j k : V} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    0 ≤ (7 - 1 / (m : ℝ)) + a * (gram s i j + 1 + 1 / m) + b * (gram s i k + 1 + 1 / m)
      + a * b * (gram s j k + 1 + 1 / m) := by
  rw [← h.bf_self_ten m4 hs i, ← h.bf_eq hm m4 hij, ← h.bf_eq hm m4 hik, ← h.bf_eq hm m4 hjk]
  simp only [bf, mul_sum, ← sum_add_distrib]
  refine sum_nonneg fun x hx => ?_
  have q0 := h.qw_nonneg hm m4 hx
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases h.sign x hx i with h1 | h1 <;> rcases h.sign x hx j with h2 | h2 <;>
    rcases h.sign x hx k with h3 | h3 <;> simp only [h1, h2, h3] <;> push_cast <;> linarith

/-- The triangle rule for the products: three different sites cannot have all their three
products in `{-4, 2}`. -/
theorem IsPairLaw.no_triangle_gram (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) (hs : s.card = 4 * m + 12) {i j k : V} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h1 : gram s i j = -4 ∨ gram s i j = 2) (h2 : gram s i k = -4 ∨ gram s i k = 2)
    (h3 : gram s j k = -4 ∨ gram s j k = 2) : False := by
  have m1 : (4 : ℝ) ≤ m := by exact_mod_cast m4
  have e0 : (0 : ℝ) < 1 / m := by positivity
  have e1 : 1 / (m : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have t := h.gram_triple i j k
  have b1 := h.budget hm m4 hs hij hjk hik (a := 1) (b := 1) (by simp) (by simp)
  have b2 := h.budget hm m4 hs hij hjk hik (a := 1) (b := -1) (by simp) (by simp)
  have b3 := h.budget hm m4 hs hij hjk hik (a := -1) (b := 1) (by simp) (by simp)
  have b4 := h.budget hm m4 hs hij hjk hik (a := -1) (b := -1) (by simp) (by simp)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rw [h1, h2, h3] at b1 b2 b3 b4 t <;> push_cast at b1 b2 b3 b4 <;>
    first
      | (exfalso; omega)
      | linarith

/-- The two parts and the matrix `S`. -/
theorem IsPairLaw.structure_ten (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) (hs : s.card = 4 * m + 12) :
    ∃ (c : V → ℤ) (S : V → V → ℤ), (∀ i, c i = 1 ∨ c i = -1) ∧ (∀ i j, S i j = S j i) ∧
      (∀ i j, i ≠ j → gram s i j = 4 * S i j + c i * c j - 1) ∧
      (∀ i j, i ≠ j → S i j = -1 ∨ S i j = 0 ∨ S i j = 1) ∧
      (∀ i j, i ≠ j → c i ≠ c j → 0 ≤ S i j) ∧
      (∀ i, 4 * ∑ j ∈ univ.erase i, S i j + c i * ∑ j, c j = -10) ∧
      ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
        ¬((c i * c j * S i j = -1) ∧ (c j * c k * S j k = -1) ∧ (c i * c k * S i k = -1)) := by
  classical
  obtain ⟨o⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let c : V → ℤ := fun i => if (4 : ℤ) ∣ gram s o i then 1 else -1
  have hc : ∀ i, c i = 1 ∨ c i = -1 := fun i => by by_cases hi : (4 : ℤ) ∣ gram s o i <;> simp [c, hi]
  have ev : ∀ i j, (2 : ℤ) ∣ gram s i j := fun i j => by
    have := h.gram_agree i j; omega
  have dv : ∀ i j, (4 : ℤ) ∣ gram s i j - c i * c j + 1 := fun i j => by
    have t := h.gram_triple o i j
    have e1 := ev o i; have e2 := ev o j; have e3 := ev i j
    by_cases h1 : (4 : ℤ) ∣ gram s o i <;> by_cases h2 : (4 : ℤ) ∣ gram s o j <;>
      simp only [c, h1, h2, ite_true, ite_false] <;> omega
  have eq : ∀ i j, gram s i j = 4 * ((gram s i j - c i * c j + 1) / 4) + c i * c j - 1 :=
    fun i j => by have := dv i j; omega
  have rng : ∀ i j, i ≠ j → ((gram s i j - c i * c j + 1) / 4 = -1 ∨
      (gram s i j - c i * c j + 1) / 4 = 0 ∨ (gram s i j - c i * c j + 1) / 4 = 1) ∧
      (c i ≠ c j → 0 ≤ (gram s i j - c i * c j + 1) / 4) := fun i j hij => by
    have l := h.gram_low_ten hm m4 hs hij
    have u := h.gram_high_ten hm m4 hs hij
    have d := dv i j
    rcases hc i with h1 | h1 <;> rcases hc j with h2 | h2 <;> rw [h1, h2] at d ⊢ <;>
      constructor <;> omega
  refine ⟨c, fun i j => (gram s i j - c i * c j + 1) / 4, hc, fun i j => ?_, fun i j _ => eq i j,
    fun i j hij => (rng i j hij).1, fun i j hij => (rng i j hij).2, fun i => ?_, ?_⟩
  · simp only [gram_comm i j, mul_comm (c i)]
  · have r := h.gram_row (by omega) i
    rw [← add_sum_erase _ _ (mem_univ i), h.gram_self, hs] at r
    have q : ∑ j ∈ univ.erase i, gram s i j
        = 4 * ∑ j ∈ univ.erase i, (gram s i j - c i * c j + 1) / 4
          + c i * ∑ j ∈ univ.erase i, c j - (4 * m + 1 : ℕ) := by
      have cd : (univ.erase i).card = 4 * m + 1 := by
        rw [card_erase_of_mem (mem_univ i), card_univ]; omega
      rw [← cd, card_eq_sum_ones, mul_sum, mul_sum]; push_cast
      rw [← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => eq i j
    have t : ∑ j, c j = c i + ∑ j ∈ univ.erase i, c j := (add_sum_erase _ _ (mem_univ i)).symm
    have ci : c i * c i = 1 := by rcases hc i with h1 | h1 <;> simp [h1]
    rw [q] at r; rw [t, mul_add, ci]; push_cast at r; linarith
  · rintro i j k hij hjk hik ⟨a1, a2, a3⟩
    have key : ∀ u v, c u * c v * ((gram s u v - c u * c v + 1) / 4) = -1 →
        gram s u v = -4 ∨ gram s u v = 2 := fun u v a => by
      have := eq u v
      rcases hc u with h1 | h1 <;> rcases hc v with h2 | h2 <;> rw [h1, h2] at a this <;> omega
    exact h.no_triangle_gram hm m4 hs hij hjk hik (key i j a1) (key i k a3) (key j k a2)

end PVGEight
