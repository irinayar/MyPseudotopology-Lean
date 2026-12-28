import LeanCheck.PVGEightSupport
import Mathlib.Tactic.LinearCombination

/-!
# At least `n + 8` patterns when `n ≡ 2 (mod 4)`

A boundary law on `n` sites with `n ≡ 2 (mod 4)` and `n ≥ 10` uses at least `n + 8` patterns.
With the laws of `PVGEightSupport` this gives `S 10 = 18` and `S 14 = 22`.

Main results:
* `IsPairLaw.agree_card`: every two sites agree in at least `(n + 6) / 2` used patterns;
* `IsPairLaw.lower`: at least `n + 8` patterns; fairness of the bits is not assumed;
* `IsPairLaw.lower_classes`: at least `n + 8` classes `{x, -x}`;
* `S_ten`, `S_fourteen_eq`: the values of `S 10` and `S 14`.
-/

open Finset

namespace PVGEight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A law on sign patterns with total mass `1` and all pair correlations `-1 / (n - 1)`.
The bits need not be fair. `s` is the set of patterns of positive probability. -/
structure IsPairLaw (s : Finset (V → ℤ)) (p : (V → ℤ) → ℝ) : Prop where
  pos : ∀ x ∈ s, 0 < p x
  sign : ∀ x ∈ s, ∀ v, x v = 1 ∨ x v = -1
  total : ∑ x ∈ s, p x = 1
  corr : ∀ u v, u ≠ v →
    ∑ x ∈ s, p x * ((x u : ℝ) * (x v : ℝ)) = -1 / ((Fintype.card V : ℝ) - 1)

omit [DecidableEq V] in
theorem IsBoundaryLaw.isPairLaw {s : Finset (V → ℤ)} {p : (V → ℤ) → ℝ}
    (h : IsBoundaryLaw s p) : IsPairLaw s p := ⟨h.pos, h.sign, h.total, h.corr⟩

variable {s : Finset (V → ℤ)} {p : (V → ℤ) → ℝ}

/-- The second moment of `a · X` for a law with these pair correlations. -/
theorem IsPairLaw.second_moment (h : IsPairLaw s p) (a : V → ℝ) :
    ∑ x ∈ s, p x * (∑ v, a v * (x v : ℝ)) ^ 2
      = ∑ v, a v ^ 2 + -1 / ((Fintype.card V : ℝ) - 1) * ((∑ v, a v) ^ 2 - ∑ v, a v ^ 2) := by
  set c : ℝ := -1 / ((Fintype.card V : ℝ) - 1) with hc
  have sq : ∀ v, ∑ x ∈ s, p x * ((x v : ℝ) * (x v : ℝ)) = 1 := fun v => by
    rw [← h.total]
    refine sum_congr rfl fun x hx => ?_
    rcases h.sign x hx v with h | h <;> simp [h]
  have e : ∀ u v, ∑ x ∈ s, p x * ((x u : ℝ) * (x v : ℝ))
      = c + (if u = v then 1 - c else 0) := by
    intro u v; split_ifs with huv
    · subst huv; rw [sq]; ring
    · rw [h.corr u v huv]; ring
  calc ∑ x ∈ s, p x * (∑ v, a v * (x v : ℝ)) ^ 2
      = ∑ x ∈ s, ∑ u, ∑ v, a u * a v * (p x * ((x u : ℝ) * (x v : ℝ))) := by
        refine sum_congr rfl fun x _ => ?_
        rw [pow_two, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun v _ => by ring
    _ = ∑ u, ∑ v, a u * a v * ∑ x ∈ s, p x * ((x u : ℝ) * (x v : ℝ)) := by
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun v _ => by rw [mul_sum]
    _ = ∑ u, (a u * c * (∑ v, a v) + a u ^ 2 * (1 - c)) := by
        refine sum_congr rfl fun u _ => ?_
        simp only [e, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
        rw [mul_sum]
        congr 1
        · exact sum_congr rfl fun v _ => by ring
        · ring
    _ = _ := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul]; ring

/-- Every pattern of positive probability is balanced. -/
theorem IsPairLaw.balanced (h : IsPairLaw s p) (hV : 2 ≤ Fintype.card V)
    {x : V → ℤ} (hx : x ∈ s) : ∑ v, x v = 0 := by
  have hm : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  have h2 := h.second_moment (fun _ => 1)
  have h0 : (Fintype.card V : ℝ) + -1 / ((Fintype.card V : ℝ) - 1)
      * ((Fintype.card V : ℝ) ^ 2 - Fintype.card V) = 0 := by
    have : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, h0] at h2
  have := (sum_eq_zero_iff_of_nonneg
    (fun y hy => mul_nonneg (h.pos y hy).le (sq_nonneg _))).mp h2 x hx
  have h3 : (∑ v, (x v : ℝ)) = 0 := by
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (IsPairLaw.pos ‹_› x hx).ne'
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp h
  exact_mod_cast h3

/-- No used pattern is heavy: `p x ≤ (n - 2) / ((n - 1) (n + 2))`. -/
theorem IsPairLaw.atom (h : IsPairLaw s p) (h4 : Fintype.card V % 4 = 2)
    (h6 : 6 ≤ Fintype.card V) {x : V → ℤ} (hx : x ∈ s) :
    p x * (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) + 2)) ≤ (Fintype.card V : ℝ) - 2 := by
  have hV : 2 ≤ Fintype.card V := by omega
  have hm : (6 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h6
  have m2 : ∑ y ∈ s, p y * ((∑ v, x v * y v : ℤ) : ℝ) ^ 2
      = (Fintype.card V : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) := by
    have h2 := h.second_moment (fun v => (x v : ℝ))
    have b : ∑ v, (x v : ℝ) = 0 := by exact_mod_cast h.balanced hV hx
    have q : ∑ v, (x v : ℝ) ^ 2 = Fintype.card V := by
      have : ∀ v, (x v : ℝ) ^ 2 = 1 := fun v => by
        rcases h.sign x hx v with h | h <;> simp [h]
      simp [this]
    push_cast
    rw [h2, b, q]
    have : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have tot : ∑ y ∈ s, p y * (((∑ v, x v * y v : ℤ) : ℝ) ^ 2 - 4) = n ^ 2 / (n - 1) - 4 := by
    rw [← m2]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h.total, one_mul]
  have nn : ∀ y ∈ s, 0 ≤ p y * (((∑ v, x v * y v : ℤ) : ℝ) ^ 2 - 4) := by
    intro y hy
    refine mul_nonneg (h.pos y hy).le ?_
    have hd := four_dvd (h.sign x hx) (h.sign y hy) (h.balanced hV hx) (h.balanced hV hy)
    obtain ⟨k, hk⟩ : ∃ k : ℤ, ∑ v, x v * y v = 4 * k + 2 :=
      ⟨(∑ v, x v * y v) / 4, by omega⟩
    rw [hk]
    have : 0 ≤ (4 * k + 2) ^ 2 - 4 := by
      rcases le_or_gt 0 k with h | h
      · nlinarith
      · have h1 : k + 1 ≤ 0 := h
        nlinarith [mul_nonneg_of_nonpos_of_nonpos h.le h1]
    exact_mod_cast this
  have key := single_le_sum nn hx
  rw [tot, self_product (h.sign x hx)] at key
  have key' : p x * (n ^ 2 - 4) ≤ n ^ 2 / (n - 1) - 4 := by simpa [← hn] using key
  have h1 : 0 < n - 1 := by linarith
  have h2 : 0 < n - 2 := by linarith
  have e : n ^ 2 / (n - 1) - 4 = (n - 2) ^ 2 / (n - 1) := by field_simp; ring
  rw [e, le_div_iff₀ h1] at key'
  refine le_of_mul_le_mul_right ?_ h2
  calc _ = p x * (n ^ 2 - 4) * (n - 1) := by ring
    _ ≤ (n - 2) ^ 2 := key'
    _ = _ := by ring

/-- The used patterns with equal bits at `i` and `j`. -/
def agree (s : Finset (V → ℤ)) (i j : V) : Finset (V → ℤ) := s.filter (fun x => x i = x j)

/-- The column sum at `k` of the patterns in `agree s i j`, with the sign chosen by site `i`. -/
def colSum (s : Finset (V → ℤ)) (i j k : V) : ℤ := ∑ x ∈ agree s i j, x i * x k

omit [DecidableEq V] in
theorem IsPairLaw.sum_agree (h : IsPairLaw s p) (i j : V) (f : (V → ℤ) → ℝ) :
    ∑ x ∈ agree s i j, p x * f x
      = ∑ x ∈ s, p x * ((1 + (x i : ℝ) * (x j : ℝ)) / 2 * f x) := by
  rw [agree, sum_filter]
  refine sum_congr rfl fun x hx => ?_
  rcases h.sign x hx i with h1 | h1 <;> rcases h.sign x hx j with h2 | h2 <;>
    simp [h1, h2]

omit [DecidableEq V] in
theorem IsPairLaw.mass_agree (h : IsPairLaw s p) (h2 : 2 ≤ Fintype.card V) {i j : V}
    (hij : i ≠ j) : (∑ x ∈ agree s i j, p x) * (2 * ((Fintype.card V : ℝ) - 1))
      = (Fintype.card V : ℝ) - 2 := by
  have hm : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h2
  have e := h.sum_agree i j (fun _ => 1)
  simp only [mul_one] at e
  have : ∑ x ∈ s, p x * ((1 + (x i : ℝ) * (x j : ℝ)) / 2)
      = (∑ x ∈ s, p x) / 2 + (∑ x ∈ s, p x * ((x i : ℝ) * (x j : ℝ))) / 2 := by
    rw [sum_div, sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [e, this, h.total, h.corr i j hij]
  have : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  field_simp; ring

omit [DecidableEq V] in
theorem IsPairLaw.corr_agree (h : IsPairLaw s p) {i j k : V} (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ x ∈ agree s i j, p x * ((x i : ℝ) * (x k : ℝ)) = -1 / ((Fintype.card V : ℝ) - 1) := by
  rw [h.sum_agree i j (fun x => (x i : ℝ) * (x k : ℝ))]
  have : ∑ x ∈ s, p x * ((1 + (x i : ℝ) * (x j : ℝ)) / 2 * ((x i : ℝ) * (x k : ℝ)))
      = (∑ x ∈ s, p x * ((x i : ℝ) * (x k : ℝ))) / 2
        + (∑ x ∈ s, p x * ((x j : ℝ) * (x k : ℝ))) / 2 := by
    rw [sum_div, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rcases h.sign x hx i with h1 | h1 <;> simp [h1] <;> ring
  rw [this, h.corr i k hik, h.corr j k hjk]; ring

/-- The estimate for a column sum. In the article it reads `|T + 1 + ε| ≤ g`. -/
theorem IsPairLaw.colSum_bound (h : IsPairLaw s p) (h4 : Fintype.card V % 4 = 2)
    (h6 : 6 ≤ Fintype.card V) {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (e : ℤ)
    (he : e = 1 ∨ e = -1) :
    2 * e * (colSum s i j k * ((Fintype.card V : ℤ) - 2) + (Fintype.card V + 2))
      ≤ ((Fintype.card V : ℤ) - 2) * (2 * (agree s i j).card - (Fintype.card V + 2)) := by
  have hm : (6 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h6
  have mass := h.mass_agree (by omega) hij
  have cor := h.corr_agree hik hjk
  have nn : 0 ≤ ∑ x ∈ agree s i j,
      (((Fintype.card V : ℝ) - 2) - p x * (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) + 2)))
        * (1 - (e : ℝ) * ((x i : ℝ) * (x k : ℝ))) := by
    refine sum_nonneg fun x hx => ?_
    have hx' := (mem_filter.mp hx).1
    refine mul_nonneg (sub_nonneg.mpr (h.atom h4 h6 hx')) ?_
    rcases h.sign x hx' i with h1 | h1 <;> rcases h.sign x hx' k with h2 | h2 <;>
      rcases he with h3 | h3 <;> simp [h1, h2, h3]
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have h1 : 0 < n - 1 := by linarith
  have cor' : (∑ x ∈ agree s i j, p x * ((x i : ℝ) * (x k : ℝ))) * (n - 1) = -1 := by
    rw [cor]; field_simp
  have ex : ∑ x ∈ agree s i j, ((n - 2) - p x * ((n - 1) * (n + 2)))
        * (1 - (e : ℝ) * ((x i : ℝ) * (x k : ℝ)))
      = (n - 2) * (agree s i j).card - (n - 1) * (n + 2) * (∑ x ∈ agree s i j, p x)
        - e * (n - 2) * (colSum s i j k : ℝ)
        + e * ((n - 1) * (n + 2)) * ∑ x ∈ agree s i j, p x * ((x i : ℝ) * (x k : ℝ)) := by
    rw [colSum]; push_cast
    rw [mul_sum, mul_sum, mul_sum, card_eq_sum_ones]; push_cast
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [ex] at nn
  have fin : (2 : ℝ) * e * (colSum s i j k * (n - 2) + (n + 2))
      ≤ (n - 2) * (2 * (agree s i j).card - (n + 2)) := by
    linear_combination 2 * nn - (n + 2) * mass + 2 * e * (n + 2) * cor'
  rw [hn] at fin
  exact_mod_cast fin

omit [DecidableEq V] in
theorem IsPairLaw.colSum_parity (h : IsPairLaw s p) (i j k : V) :
    (2 : ℤ) ∣ colSum s i j k - (agree s i j).card := by
  have : colSum s i j k - (agree s i j).card = ∑ x ∈ agree s i j, (x i * x k - 1) := by
    rw [sum_sub_distrib, colSum]; simp
  rw [this]
  refine dvd_sum fun x hx => ?_
  have hx' := (mem_filter.mp hx).1
  rcases h.sign x hx' i with h1 | h1 <;> rcases h.sign x hx' k with h2 | h2 <;> simp [h1, h2]

theorem IsPairLaw.colSum_total (h : IsPairLaw s p) (h2 : 2 ≤ Fintype.card V) {i j : V}
    (hij : i ≠ j) :
    ∑ k ∈ (univ.erase i).erase j, colSum s i j k = -2 * (agree s i j).card := by
  simp only [colSum]
  rw [sum_comm, card_eq_sum_ones]; push_cast
  rw [mul_sum]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hx', hx2⟩ := mem_filter.mp hx
  have b := h.balanced h2 hx'
  have e1 := add_sum_erase univ x (mem_univ i)
  have e2 := add_sum_erase (univ.erase i) x (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)
  rw [← mul_sum]
  have e3 : ∑ k ∈ (univ.erase i).erase j, x k = -2 * x i := by linarith
  rw [e3]
  rcases h.sign x hx' i with h1 | h1 <;> simp [h1]

/-- Every two sites agree in at least `(n + 6) / 2` used patterns. -/
theorem IsPairLaw.agree_card (h : IsPairLaw s p) (h4 : Fintype.card V % 4 = 2)
    (h10 : 10 ≤ Fintype.card V) {i j : V} (hij : i ≠ j) :
    Fintype.card V + 6 ≤ 2 * (agree s i j).card := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Fintype.card V = 4 * m + 2 := ⟨Fintype.card V / 4, by omega⟩
  have hm2 : (2 : ℤ) ≤ m := by omega
  have hK : ((univ.erase i).erase j).card = 4 * m := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), card_erase_of_mem (mem_univ i),
      card_univ]; omega
  have hb : ∀ k ∈ (univ.erase i).erase j, ∀ e : ℤ, e = 1 ∨ e = -1 →
      e * (m * (colSum s i j k + 1) + 1) ≤ m * ((agree s i j).card - 2 * m - 2) := by
    intro k hk e he
    have hk1 := (mem_erase.mp hk).1
    have hk2 := (mem_erase.mp (mem_erase.mp hk).2).1
    have := h.colSum_bound h4 (by omega) hij (Ne.symm hk2) (Ne.symm hk1) e he
    rw [hm] at this; push_cast at this
    linarith
  have hT := h.colSum_total (by omega) hij
  obtain ⟨k0, hk0⟩ : ((univ.erase i).erase j).Nonempty := by
    rw [← card_pos, hK]; omega
  by_contra hlt
  have a1 := hb k0 hk0 1 (Or.inl rfl)
  have a2 := hb k0 hk0 (-1) (Or.inr rfl)
  set N : ℤ := ((agree s i j).card : ℤ) with hN
  have hN1 : 2 * (m : ℤ) + 2 ≤ N := by
    by_contra hc
    have : N - 2 * m - 2 ≤ -1 := by omega
    nlinarith
  have hN2 : N = 2 * m + 2 ∨ N = 2 * m + 3 := by omega
  rcases hN2 with e | e
  · -- the value `g = 0`
    have h0 : (m : ℤ) * (colSum s i j k0 + 1) = -1 := by
      have : N - 2 * m - 2 = 0 := by omega
      rw [this] at a1 a2; linarith
    have : (m : ℤ) ∣ 1 := ⟨-(colSum s i j k0 + 1), by linarith⟩
    have := Int.le_of_dvd one_pos this
    omega
  · -- the value `g = 1`
    have hall : ∀ k ∈ (univ.erase i).erase j, colSum s i j k = -1 := by
      intro k hk
      have b1 := hb k hk 1 (Or.inl rfl)
      have b2 := hb k hk (-1) (Or.inr rfl)
      have hg : N - 2 * m - 2 = 1 := by omega
      rw [hg] at b1 b2
      have par := h.colSum_parity i j k
      rw [← hN] at par
      by_contra hne
      rcases lt_or_gt_of_ne hne with hl | hl
      · have : colSum s i j k + 1 ≤ -2 := by omega
        nlinarith
      · have : 2 ≤ colSum s i j k + 1 := by omega
        nlinarith
    rw [sum_congr rfl hall, sum_const, hK] at hT
    simp only [nsmul_eq_mul] at hT
    push_cast at hT
    omega

/-- **Main theorem.** If `n ≡ 2 (mod 4)` and `n ≥ 10`, a law on sign patterns on `n` sites with all
pair correlations `-1 / (n - 1)` uses at least `n + 8` patterns. Fairness is not assumed. -/
theorem IsPairLaw.lower (h : IsPairLaw s p) (h4 : Fintype.card V % 4 = 2)
    (h10 : 10 ≤ Fintype.card V) : Fintype.card V + 8 ≤ s.card := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Fintype.card V = 4 * m + 2 := ⟨Fintype.card V / 4, by omega⟩
  obtain ⟨i⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have count : ∑ j ∈ univ.erase i, 2 * ((agree s i j).card : ℤ)
      = s.card * ((Fintype.card V : ℤ) - 2) := by
    have e : ∀ j, 2 * ((agree s i j).card : ℤ) = ∑ x ∈ s, (1 + x i * x j) := by
      intro j
      rw [agree, card_filter]; push_cast; rw [mul_sum]
      refine sum_congr rfl fun x hx => ?_
      rcases h.sign x hx i with h1 | h1 <;> rcases h.sign x hx j with h2 | h2 <;> simp [h1, h2]
    simp only [e]
    rw [sum_comm, card_eq_sum_ones]; push_cast
    rw [sum_mul]
    refine sum_congr rfl fun x hx => ?_
    have b := h.balanced (by omega) hx
    have e1 := add_sum_erase univ x (mem_univ i)
    have e3 : ∑ j ∈ univ.erase i, x j = - x i := by linarith
    rw [sum_add_distrib, ← mul_sum, e3, sum_const, card_erase_of_mem (mem_univ i), card_univ, hm]
    push_cast
    rcases h.sign x hx i with h1 | h1 <;> simp [h1]
  have low : ∑ j ∈ univ.erase i, ((Fintype.card V : ℤ) + 6)
      ≤ ∑ j ∈ univ.erase i, 2 * ((agree s i j).card : ℤ) := by
    refine sum_le_sum fun j hj => ?_
    exact_mod_cast h.agree_card h4 h10 (Ne.symm (mem_erase.mp hj).1)
  rw [count, sum_const, card_erase_of_mem (mem_univ i), card_univ, hm] at low
  simp only [nsmul_eq_mul] at low
  push_cast at low
  by_contra hlt
  have hs : (s.card : ℤ) ≤ 4 * m + 9 := by omega
  have : (s.card : ℤ) * (4 * m + 2 - 2) ≤ (4 * m + 9) * (4 * m + 2 - 2) :=
    mul_le_mul_of_nonneg_right hs (by omega)
  have e : ((4 * m + 2 - 1 : ℕ) : ℤ) = 4 * m + 1 := by omega
  push_cast at e low
  nlinarith

/-- The same for classes `{x, -x}`: if `t` contains `x` or `-x` for every used pattern `x`, then
`t` has at least `n + 8` elements. -/
theorem IsPairLaw.lower_classes (h : IsPairLaw s p) (h4 : Fintype.card V % 4 = 2)
    (h10 : 10 ≤ Fintype.card V) (t : Finset (V → ℤ)) (ht : ∀ x ∈ s, x ∈ t ∨ -x ∈ t) :
    Fintype.card V + 8 ≤ t.card := by
  classical
  let r : (V → ℤ) → (V → ℤ) := fun x => if x ∈ t then x else -x
  have hr : ∀ x, r x = x ∨ r x = -x := fun x => by
    by_cases hx : x ∈ t <;> simp [r, hx]
  have key : ∀ f : (V → ℤ) → ℝ, (∀ x, f (-x) = f x) →
      ∑ y ∈ s.image r, (∑ x ∈ s.filter (fun x => r x = y), p x) * f y = ∑ x ∈ s, p x * f x := by
    intro f hf
    rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image r) (g := r)
      (fun x hx => mem_image_of_mem r hx)]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [← (mem_filter.mp hx).2]
    rcases hr x with e | e <;> rw [e]
    rw [hf]
  have law : IsPairLaw (s.image r) (fun y => ∑ x ∈ s.filter (fun x => r x = y), p x) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact sum_pos (fun z hz => h.pos z (mem_filter.mp hz).1) ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
    · intro y hy v
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      rcases hr x with e | e <;> rcases h.sign x hx v with h1 | h1 <;> simp [e, h1]
    · have := key (fun _ => 1) (fun _ => rfl)
      simpa [h.total] using this
    · intro u v huv
      have := key (fun x => (x u : ℝ) * (x v : ℝ)) (fun x => by simp)
      rw [this, h.corr u v huv]
  refine (law.lower h4 h10).trans (card_le_card ?_)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  by_cases hxt : x ∈ t
  · simp [r, hxt]
  · simpa [r, hxt] using (ht x hx).resolve_left hxt

/-- `S n ≥ n + 8` for `n ≡ 2 (mod 4)`, `n ≥ 10`, if some boundary law exists on `n` sites. -/
theorem S_lower_twomodfour {n k : ℕ} (h : HasLaw (Fin n) k) (h4 : n % 4 = 2) (h10 : 10 ≤ n) :
    n + 8 ≤ S n := by
  obtain ⟨s, p, hp, hc⟩ : HasLaw (Fin n) (S n) := Nat.sInf_mem (s := {k | HasLaw (Fin n) k}) ⟨k, h⟩
  have := hp.isPairLaw.lower (by simpa using h4) (by simpa using h10)
  rw [Fintype.card_fin] at this; omega

theorem S_ten : S 10 = 18 :=
  le_antisymm (S_le hasLaw_10) (S_lower_twomodfour hasLaw_10 (by norm_num) (by norm_num))
theorem S_fourteen_eq : S 14 = 22 :=
  le_antisymm (S_le hasLaw_14) (S_lower_twomodfour hasLaw_14 (by norm_num) (by norm_num))
theorem S_eighteen : 26 ≤ S 18 ∧ S 18 ≤ 30 :=
  ⟨S_lower_twomodfour hasLaw_18 (by norm_num) (by norm_num), S_le hasLaw_18⟩
theorem S_twentytwo : 30 ≤ S 22 ∧ S 22 ≤ 34 :=
  ⟨S_lower_twomodfour hasLaw_22 (by norm_num) (by norm_num), S_le hasLaw_22⟩
theorem S_twentysix : 34 ≤ S 26 ∧ S 26 ≤ 42 :=
  ⟨S_lower_twomodfour hasLaw_26 (by norm_num) (by norm_num), S_le hasLaw_26⟩

end PVGEight
