import Mathlib

/-!
# PVGfour: characters that are small on the points with `‖y s n‖` small

`s n` is a sequence of positive integers with `s (n+1) = r n * s n`, `r n ≥ 8` and `r n → ∞`
(in the article `s n = 2^((n+1)^2)`).

* `characters`: an additive map `φ : ℝ → ℝ/ℤ` with `‖φ y‖ ≤ 1/4` whenever `|y| ≤ η` and
  `‖y s n‖ ≤ η` for all `n` is `y ↦ t y` plus a finite integer combination of the limits of
  `y s n` along free ultrafilters, where `t = t₀ + ∑ m k * s (k+1)`; all coefficients are bounded
  in terms of `s` and `η` only.
* `polar_sequence`: the compactness argument that gives local quasi-convexity from such bounds.

Not formalized: the statements on the group topologies that follow.
A Lean proof verifies its formal statement; its correspondence with the article requires review.
-/

namespace PVGFour
namespace Reflexive

open Filter Topology

abbrev T : Type := AddCircle (1 : ℝ)

lemma coe_int (z : ℤ) : (((z : ℝ)) : T) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨z, by simp⟩

lemma exists_rep (x : T) : ∃ b : ℝ, |b| ≤ 1 / 2 ∧ (b : T) = x := by
  obtain ⟨u, rfl⟩ : ∃ u : ℝ, (u : T) = x := QuotientAddGroup.mk_surjective x
  refine ⟨u - round u, abs_sub_round u, ?_⟩
  rw [AddCircle.coe_sub, coe_int, sub_zero]

lemma norm_rep {b : ℝ} (hb : |b| ≤ 1 / 2) : ‖(b : T)‖ = |b| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using hb)

lemma norm_coe_le (x : ℝ) : ‖(x : T)‖ ≤ |x| := by
  have h : ‖(x : T)‖ = |x - round x| := by
    rw [AddCircle.norm_eq]
    norm_num
  rw [h]
  simpa using round_le x 0

lemma norm_coe_sub_int (x : ℝ) (z : ℤ) : ‖(x : T)‖ ≤ |x - z| := by
  have h : (x : T) = ((x - z : ℝ) : T) := by rw [AddCircle.coe_sub, coe_int, sub_zero]
  rw [h]
  exact norm_coe_le _

/-- Two reals of absolute value at most `1/4` that agree modulo `1` are equal; more generally
a real of absolute value `< 1` that vanishes modulo `1` is `0`. -/
lemma eq_zero_of_coe {x : ℝ} (h : (x : T) = 0) (hx : |x| < 1) : x = 0 := by
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  have hn' : (n : ℝ) = x := by simpa using hn
  rw [← hn'] at hx ⊢
  have : |n| < 1 := by exact_mod_cast hx
  have : n = 0 := Int.abs_lt_one_iff.1 this
  simp [this]

lemma norm_le_of_multiples (x : T) (N : ℕ) (hN : 1 ≤ N)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ N → ‖j • x‖ ≤ 1 / 4) : ‖x‖ ≤ 1 / (4 * N) := by
  obtain ⟨b, hb, rfl⟩ := exists_rep x
  have key : ∀ j : ℕ, 1 ≤ j → j ≤ N → |(j : ℝ) * b| ≤ 1 / 4 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro h1N
      have := h 1 le_rfl h1N
      rw [one_smul, norm_rep hb] at this
      simpa using this
    | succ j hj ih =>
      intro hjN
      have h1 := ih (by omega)
      have h2 : |b| ≤ 1 / 4 := by
        have := h 1 le_rfl hN
        rwa [one_smul, norm_rep hb] at this
      have h3 : |((j + 1 : ℕ) : ℝ) * b| ≤ 1 / 2 := by
        have : ((j + 1 : ℕ) : ℝ) * b = (j : ℝ) * b + b := by push_cast; ring
        rw [this]
        exact (abs_add_le _ _).trans (by linarith)
      have h4 := h (j + 1) (by omega) hjN
      have h5 : (j + 1) • (b : T) = ((((j + 1 : ℕ) : ℝ) * b : ℝ) : T) := by
        rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
      rwa [h5, norm_rep h3] at h4
  have hN' := key N hN le_rfl
  rw [abs_mul, Nat.abs_cast] at hN'
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [norm_rep hb, le_div_iff₀ (by positivity)]
  nlinarith

lemma eq_zero_of_norm_small (x : T) (h : ∀ N : ℕ, 1 ≤ N → ‖x‖ ≤ 1 / (4 * N)) : x = 0 := by
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have h1 := h (n + 1) (by omega)
  have h2 : (1 : ℝ) / (4 * ((n + 1 : ℕ) : ℝ)) ≤ 1 / ((n : ℝ) + 1) := by
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  linarith

/-! ## The sequence -/

section Sequence

variable {s r : ℕ → ℕ}

lemma s_pos (h0 : 2 ≤ s 0) (hs : ∀ n, s (n + 1) = r n * s n) (h8 : ∀ n, 8 ≤ r n) (n : ℕ) :
    0 < s n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [hs n]
    exact Nat.mul_pos (by have := h8 n; omega) ih

lemma s_dvd (hs : ∀ n, s (n + 1) = r n * s n) {m n : ℕ} (h : m ≤ n) : s m ∣ s n := by
  induction n, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ n _ ih =>
    rw [hs n]
    exact Dvd.dvd.mul_left ih _

lemma ratio (h0 : 2 ≤ s 0) (hs : ∀ n, s (n + 1) = r n * s n) (h8 : ∀ n, 8 ≤ r n) (n j : ℕ) :
    (s n : ℝ) / s (n + j) ≤ (1 / 8) ^ j := by
  have hp : ∀ k, (0 : ℝ) < s k := fun k => by exact_mod_cast s_pos h0 hs h8 k
  induction j with
  | zero => simp [(hp n).ne']
  | succ j ih =>
    have h1 : (s (n + (j + 1)) : ℝ) = (r (n + j) : ℝ) * s (n + j) := by
      rw [← add_assoc, hs (n + j)]
      push_cast
      rfl
    have h2 : (8 : ℝ) ≤ r (n + j) := by exact_mod_cast h8 (n + j)
    have h3 : (s n : ℝ) / s (n + (j + 1)) = ((s n : ℝ) / s (n + j)) * (1 / r (n + j)) := by
      rw [h1]
      have := (hp (n + j)).ne'
      have : (r (n + j) : ℝ) ≠ 0 := by positivity
      field_simp
    rw [h3, pow_succ]
    exact mul_le_mul ih (one_div_le_one_div_of_le (by norm_num) h2) (by positivity) (by positivity)

/-- The basic estimate for the points `∑ c k / s (k+1)` with `|c k| ≤ C r k`. -/
lemma tail (h0 : 2 ≤ s 0) (hs : ∀ n, s (n + 1) = r n * s n) (h8 : ∀ n, 8 ≤ r n)
    (c : ℕ → ℤ) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ k, |(c k : ℝ)| ≤ C * r k) :
    Summable (fun k => (c k : ℝ) / s (k + 1)) ∧
    |∑' k, (c k : ℝ) / s (k + 1)| ≤ C * (4 / 7) ∧
    ∀ n, ∃ z : ℤ, |(∑' k, (c k : ℝ) / s (k + 1)) * s n - z - (c n : ℝ) / r n|
      ≤ C * (8 / 7) / r n := by
  have hp : ∀ k, (0 : ℝ) < s k := fun k => by exact_mod_cast s_pos h0 hs h8 k
  have hrp : ∀ k, (0 : ℝ) < r k := fun k => by
    have : 0 < r k := by have := h8 k; omega
    exact_mod_cast this
  have hsr : ∀ k, (s (k + 1) : ℝ) = (r k : ℝ) * s k := fun k => by rw [hs k]; push_cast; rfl
  have hterm : ∀ k, |(c k : ℝ) / s (k + 1)| ≤ C / s k := by
    intro k
    rw [abs_div, abs_of_pos (hp (k + 1)), hsr k, div_le_div_iff₀ (mul_pos (hrp k) (hp k)) (hp k)]
    have := mul_le_mul_of_nonneg_right (hc k) (hp k).le
    nlinarith
  have hinv : ∀ k, C / s k ≤ C / 2 * (1 / 8) ^ k := by
    intro k
    have h1 := ratio h0 hs h8 0 k
    rw [zero_add] at h1
    have h2 : (2 : ℝ) ≤ s 0 := by exact_mod_cast h0
    have h3 : 1 / (s k : ℝ) ≤ (1 / 8) ^ k / 2 := by
      have h4 : 2 / (s k : ℝ) ≤ (1 / 8) ^ k := le_trans (by gcongr) h1
      have h5 : (2 : ℝ) / s k = 2 * (1 / s k) := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h3 hC
    calc C / s k = C * (1 / s k) := by ring
      _ ≤ C * ((1 / 8) ^ k / 2) := this
      _ = C / 2 * (1 / 8) ^ k := by ring
  have hgeo : HasSum (fun k : ℕ => (1 / 8 : ℝ) ^ k) (8 / 7) := by
    have := hasSum_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)
    have e : (1 - (1 / 8 : ℝ))⁻¹ = 8 / 7 := by norm_num
    rwa [e] at this
  have hsum : Summable (fun k => (c k : ℝ) / s (k + 1)) :=
    Summable.of_norm_bounded (hgeo.summable.mul_left (C / 2))
      (fun k => by rw [Real.norm_eq_abs]; exact (hterm k).trans (hinv k))
  refine ⟨hsum, ?_, ?_⟩
  · have := tsum_of_norm_bounded (f := fun k => (c k : ℝ) / s (k + 1)) (hgeo.mul_left (C / 2))
      (fun k => by rw [Real.norm_eq_abs]; exact (hterm k).trans (hinv k))
    rw [Real.norm_eq_abs] at this
    linarith
  · intro n
    have hint : ∀ k ∈ Finset.range n, ∃ z : ℤ, (c k : ℝ) / s (k + 1) * s n = z := by
      intro k hk
      obtain ⟨q, hq⟩ := s_dvd hs (m := k + 1) (n := n) (by
        have := Finset.mem_range.1 hk; omega)
      refine ⟨c k * q, ?_⟩
      have := (hp (k + 1)).ne'
      rw [hq]
      push_cast
      field_simp
    choose! z hz using hint
    refine ⟨∑ k ∈ Finset.range n, z k, ?_⟩
    have hf : Summable (fun k => (c k : ℝ) / s (k + 1) * s n) := hsum.mul_right _
    have hsplit := hf.sum_add_tsum_nat_add (n + 1)
    rw [Finset.sum_range_succ, Finset.sum_congr rfl hz] at hsplit
    have hmid : (c n : ℝ) / s (n + 1) * s n = (c n : ℝ) / r n := by
      rw [hsr n]
      have := (hp n).ne'
      have := (hrp n).ne'
      field_simp
    rw [hmid] at hsplit
    have hrest : |∑' j, (c (j + (n + 1)) : ℝ) / s (j + (n + 1) + 1) * s n|
        ≤ C * (8 / 7) / r n := by
      have hb : ∀ j, ‖(c (j + (n + 1)) : ℝ) / s (j + (n + 1) + 1) * s n‖
          ≤ C / r n * (1 / 8) ^ j := by
        intro j
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp n)]
        refine (mul_le_mul_of_nonneg_right (hterm (j + (n + 1))) (hp n).le).trans ?_
        have h1 := ratio h0 hs h8 (n + 1) j
        have e : j + (n + 1) = n + 1 + j := by omega
        rw [e]
        have e2 : C / s (n + 1 + j) * s n = C / r n * ((s (n + 1) : ℝ) / s (n + 1 + j)) := by
          rw [hsr n]
          have := (hp n).ne'
          have := (hrp n).ne'
          have := (hp (n + 1 + j)).ne'
          field_simp
        rw [e2]
        exact mul_le_mul_of_nonneg_left h1 (div_nonneg hC (hrp n).le)
      have := tsum_of_norm_bounded (hgeo.mul_left (C / r n)) hb
      rw [Real.norm_eq_abs] at this
      refine this.trans (le_of_eq ?_)
      ring
    have e3 : (∑' k, (c k : ℝ) / s (k + 1)) * s n - ((∑ k ∈ Finset.range n, z k : ℤ) : ℝ)
        - (c n : ℝ) / r n = ∑' j, (c (j + (n + 1)) : ℝ) / s (j + (n + 1) + 1) * s n := by
      rw [← tsum_mul_right, ← hsplit]
      push_cast
      ring
    rw [e3]
    exact hrest

end Sequence

/-! ## Integer-valued finitely additive functions on the sets of naturals -/

section Atoms

variable (μ : Set ℕ → ℤ)

lemma mu_empty (hadd : ∀ B C, Disjoint B C → μ (B ∪ C) = μ B + μ C) : μ ∅ = 0 := by
  have := hadd ∅ ∅ disjoint_bot_left
  rw [Set.union_empty] at this
  omega

/-- The largest value on subsets. -/
noncomputable def top (A : Set ℕ) : ℤ := sSup (μ '' {B | B ⊆ A})

variable {μ} {M : ℤ}

lemma bdd (hbd : ∀ B, |μ B| ≤ M) (A : Set ℕ) : BddAbove (μ '' {B | B ⊆ A}) :=
  ⟨M, by
    rintro _ ⟨B, -, rfl⟩
    exact (abs_le.1 (hbd B)).2⟩

lemma le_top (hbd : ∀ B, |μ B| ≤ M) {A B : Set ℕ} (h : B ⊆ A) : μ B ≤ top μ A :=
  le_csSup (bdd hbd A) ⟨B, h, rfl⟩

lemma top_mem (hbd : ∀ B, |μ B| ≤ M) (A : Set ℕ) : ∃ B, B ⊆ A ∧ μ B = top μ A := by
  have hne : (μ '' {B | B ⊆ A}).Nonempty := ⟨μ ∅, ∅, Set.empty_subset _, rfl⟩
  exact Int.csSup_mem hne (bdd hbd A)

lemma top_le (hbd : ∀ B, |μ B| ≤ M) (A : Set ℕ) : top μ A ≤ M := by
  obtain ⟨B, -, hB⟩ := top_mem hbd A
  rw [← hB]
  exact (abs_le.1 (hbd B)).2

lemma top_nonneg (hadd : ∀ B C, Disjoint B C → μ (B ∪ C) = μ B + μ C)
    (hbd : ∀ B, |μ B| ≤ M) (A : Set ℕ) : 0 ≤ top μ A := by
  have := le_top hbd (A := A) (Set.empty_subset _)
  rwa [mu_empty μ hadd] at this

lemma top_add (hadd : ∀ B C, Disjoint B C → μ (B ∪ C) = μ B + μ C)
    (hbd : ∀ B, |μ B| ≤ M) {A A' : Set ℕ} (h : Disjoint A A') :
    top μ (A ∪ A') = top μ A + top μ A' := by
  apply le_antisymm
  · obtain ⟨B, hB, hμ⟩ := top_mem hbd (A ∪ A')
    have e : B = B ∩ A ∪ B ∩ A' := by
      rw [← Set.inter_union_distrib_left]
      exact (Set.inter_eq_left.2 hB).symm
    have hd : Disjoint (B ∩ A) (B ∩ A') := h.mono Set.inter_subset_right Set.inter_subset_right
    have h1 : μ B = μ (B ∩ A) + μ (B ∩ A') := by
      conv_lhs => rw [e]
      exact hadd _ _ hd
    rw [← hμ, h1]
    exact add_le_add (le_top hbd Set.inter_subset_right) (le_top hbd Set.inter_subset_right)
  · obtain ⟨B, hB, hμ⟩ := top_mem hbd A
    obtain ⟨B', hB', hμ'⟩ := top_mem hbd A'
    rw [← hμ, ← hμ', ← hadd B B' (h.mono hB hB')]
    exact le_top hbd (Set.union_subset_union hB hB')

/-- The variation. -/
noncomputable def var (μ : Set ℕ → ℤ) (A : Set ℕ) : ℤ := top μ A + top (fun B => -μ B) A

lemma neg_add_mu (hadd : ∀ B C, Disjoint B C → μ (B ∪ C) = μ B + μ C) :
    ∀ B C : Set ℕ, Disjoint B C → -μ (B ∪ C) = -μ B + -μ C := by
  intro B C h
  rw [hadd B C h]
  ring

lemma neg_bd (hbd : ∀ B, |μ B| ≤ M) : ∀ B, |(-μ B)| ≤ M := fun B => by rw [abs_neg]; exact hbd B

lemma var_add (hadd : ∀ B C, Disjoint B C → μ (B ∪ C) = μ B + μ C)
    (hbd : ∀ B, |μ B| ≤ M) {A A' : Set ℕ} (h : Disjoint A A') :
    var μ (A ∪ A') = var μ A + var μ A' := by
  unfold var
  rw [top_add hadd hbd h, top_add (neg_add_mu hadd) (neg_bd hbd) h]
  ring

lemma abs_le_var (hadd : ∀ B C, Disjoint B C → μ (B ∪ C) = μ B + μ C)
    (hbd : ∀ B, |μ B| ≤ M) (A : Set ℕ) : |μ A| ≤ var μ A := by
  have h1 := le_top hbd (A := A) (B := A) subset_rfl
  have h2 := le_top (neg_bd hbd) (A := A) (B := A) subset_rfl
  have h3 := top_nonneg hadd hbd A
  have h4 := top_nonneg (neg_add_mu hadd) (neg_bd hbd) A
  unfold var
  rw [abs_le]
  constructor <;> omega

lemma exists_atom (hadd : ∀ B C, Disjoint B C → μ (B ∪ C) = μ B + μ C)
    (hbd : ∀ B, |μ B| ≤ M) (X : Set ℕ) (hX : μ X ≠ 0) :
    ∃ A, μ A ≠ 0 ∧ ∀ B, B ⊆ A → μ B = 0 ∨ μ B = μ A := by
  have key : ∀ n : ℕ, ∀ X : Set ℕ, (var μ X).toNat = n → μ X ≠ 0 →
      ∃ A, μ A ≠ 0 ∧ ∀ B, B ⊆ A → μ B = 0 ∨ μ B = μ A := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro X hn hX
      by_cases h : ∀ B, B ⊆ X → μ B = 0 ∨ μ B = μ X
      · exact ⟨X, hX, h⟩
      push Not at h
      obtain ⟨B, hBX, hB0, hBX'⟩ := h
      have hd : Disjoint B (X \ B) := Set.disjoint_sdiff_right
      have hu : B ∪ X \ B = X := Set.union_sdiff_cancel hBX
      have h1 : μ X = μ B + μ (X \ B) := by
        have := hadd _ _ hd
        rwa [hu] at this
      have h2 : var μ X = var μ B + var μ (X \ B) := by
        have := var_add hadd hbd hd
        rwa [hu] at this
      have h3 : μ (X \ B) ≠ 0 := by omega
      have h4 := abs_le_var hadd hbd B
      have h5 := abs_le_var hadd hbd (X \ B)
      have h6 : 0 < |μ B| := abs_pos.2 hB0
      have h7 : 0 < |μ (X \ B)| := abs_pos.2 h3
      exact ih (var μ B).toNat (by omega) B rfl hB0
  exact key _ X rfl hX

/-- The ultrafilter given by an atom. -/
lemma atom_ultrafilter (hadd : ∀ B C, Disjoint B C → μ (B ∪ C) = μ B + μ C)
    (A : Set ℕ) (hA : μ A ≠ 0) (hat : ∀ B, B ⊆ A → μ B = 0 ∨ μ B = μ A) :
    ∃ W : Ultrafilter ℕ, ∀ B, B ∈ W ↔ μ (B ∩ A) = μ A := by
  have split : ∀ B, μ (B ∩ A) + μ (Bᶜ ∩ A) = μ A := by
    intro B
    have hd : Disjoint (B ∩ A) (Bᶜ ∩ A) :=
      (disjoint_compl_right (a := B)).mono Set.inter_subset_left Set.inter_subset_left
    have := hadd _ _ hd
    rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter] at this
    omega
  have null_sub : ∀ E F : Set ℕ, E ⊆ F → F ⊆ A → μ F = 0 → μ E = 0 := by
    intro E F hEF hFA hF
    have := hadd E (F \ E) Set.disjoint_sdiff_right
    rw [Set.union_sdiff_cancel hEF] at this
    rcases hat E (hEF.trans hFA) with h | h
    · exact h
    rcases hat (F \ E) (Set.sdiff_subset.trans hFA) with h' | h' <;> omega
  let l : Filter ℕ :=
    { sets := {B | μ (Bᶜ ∩ A) = 0}
      univ_sets := by
        show μ (Set.univᶜ ∩ A) = 0
        rw [Set.compl_univ, Set.empty_inter]
        exact mu_empty μ hadd
      sets_of_superset := by
        intro x y hx hxy
        exact null_sub _ _ (Set.inter_subset_inter_left _ (Set.compl_subset_compl.2 hxy))
          Set.inter_subset_right hx
      inter_sets := by
        intro x y hx hy
        show μ ((x ∩ y)ᶜ ∩ A) = 0
        have e : (x ∩ y)ᶜ ∩ A = xᶜ ∩ A ∪ (yᶜ ∩ A) \ (xᶜ ∩ A) := by
          rw [Set.union_sdiff_self, Set.compl_inter, Set.union_inter_distrib_right]
        rw [e, hadd _ _ Set.disjoint_sdiff_right,
          null_sub _ _ Set.sdiff_subset Set.inter_subset_right hy]
        rw [show μ (xᶜ ∩ A) = 0 from hx, add_zero] }
  have mem_l : ∀ B, B ∈ l ↔ μ (B ∩ A) = μ A := by
    intro B
    have := split B
    change μ (Bᶜ ∩ A) = 0 ↔ μ (B ∩ A) = μ A
    omega
  have hne : l.NeBot := by
    refine ⟨fun h => ?_⟩
    have : (∅ : Set ℕ) ∈ l := by rw [h]; trivial
    rw [mem_l, Set.empty_inter, mu_empty μ hadd] at this
    exact hA this.symm
  have hu : ∀ B : Set ℕ, Bᶜ ∉ l ↔ B ∈ l := by
    intro B
    rw [mem_l, mem_l]
    have h1 := split B
    rcases hat (B ∩ A) Set.inter_subset_right with h | h
    · constructor
      · intro h2
        exact absurd (by omega : μ (Bᶜ ∩ A) = μ A) h2
      · intro h2
        exact absurd (h2.symm.trans h) hA
    · constructor
      · intro _
        exact h
      · intro _ h2
        omega
  exact ⟨Ultrafilter.ofComplNotMemIff l hu, fun B => mem_l B⟩

lemma decomposition (hadd : ∀ B C, Disjoint B C → μ (B ∪ C) = μ B + μ C)
    (hbd : ∀ B, |μ B| ≤ M) (hfin : ∀ B : Set ℕ, B.Finite → μ B = 0) :
    ∃ (J : ℕ) (W : Fin J → Ultrafilter ℕ) (σ : Fin J → ℤ),
      (∑ j, |σ j|) ≤ var μ Set.univ ∧ (∀ j, (W j : Filter ℕ) ≤ cofinite) ∧
      ∀ B, μ B = ∑ j, open Classical in (if B ∈ W j then σ j else 0) := by
  have key : ∀ n : ℕ, ∀ (ν : Set ℕ → ℤ),
      (∀ B C, Disjoint B C → ν (B ∪ C) = ν B + ν C) → (∀ B, |ν B| ≤ M) →
      (∀ B : Set ℕ, B.Finite → ν B = 0) → (var ν Set.univ).toNat = n →
      ∃ (J : ℕ) (W : Fin J → Ultrafilter ℕ) (σ : Fin J → ℤ),
        (∑ j, |σ j|) ≤ var ν Set.univ ∧ (∀ j, (W j : Filter ℕ) ≤ cofinite) ∧
        ∀ B, ν B = ∑ j, open Classical in (if B ∈ W j then σ j else 0) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro ν hadd hbd hfin hn
      by_cases h : ∀ B, ν B = 0
      · refine ⟨0, Fin.elim0, Fin.elim0, ?_, fun j => j.elim0, fun B => by simp [h B]⟩
        have h1 := abs_le_var hadd hbd Set.univ
        have h2 := abs_nonneg (ν Set.univ)
        simpa using h2.trans h1
      push Not at h
      obtain ⟨X, hX⟩ := h
      obtain ⟨A, hA, hat⟩ := exists_atom hadd hbd X hX
      obtain ⟨W, hW⟩ := atom_ultrafilter hadd A hA hat
      set ν' : Set ℕ → ℤ := fun B => ν (B \ A) with hν'
      have hadd' : ∀ B C, Disjoint B C → ν' (B ∪ C) = ν' B + ν' C := by
        intro B C hd
        simp only [hν', Set.union_sdiff_distrib]
        exact hadd _ _ (hd.mono Set.sdiff_subset Set.sdiff_subset)
      have hbd' : ∀ B, |ν' B| ≤ M := fun B => hbd _
      have hfin' : ∀ B : Set ℕ, B.Finite → ν' B = 0 := fun B hB => hfin _ (hB.sdiff)
      have hsub : ∀ f : Set ℕ → ℤ,
          top (fun B => f (B \ A)) Set.univ = top f Aᶜ := by
        intro f
        unfold top
        congr 1
        ext v
        constructor
        · rintro ⟨B, -, rfl⟩
          exact ⟨B \ A, fun x hx => hx.2, rfl⟩
        · rintro ⟨B, hB, rfl⟩
          refine ⟨B, Set.subset_univ _, ?_⟩
          show f (B \ A) = f B
          rw [show B \ A = B from sdiff_eq_left.2 (Set.disjoint_left.2 fun x hx hxA => hB hx hxA)]
      have hvar' : var ν' Set.univ = var ν Aᶜ := by
        unfold var
        rw [hν']
        rw [hsub ν, hsub (fun B => -ν B)]
      have hvar : var ν Set.univ = var ν A + var ν Aᶜ := by
        have := var_add hadd hbd (disjoint_compl_right (a := A))
        rwa [Set.union_compl_self] at this
      have hAv := abs_le_var hadd hbd A
      have hApos : 0 < |ν A| := abs_pos.2 hA
      have hnn : 0 ≤ var ν Aᶜ := (abs_nonneg _).trans (abs_le_var hadd hbd Aᶜ)
      obtain ⟨J, W', σ', hσ, hco, hrep⟩ :=
        ih (var ν' Set.univ).toNat (by rw [hvar']; omega) ν' hadd' hbd' hfin' rfl
      have hWfree : (W : Filter ℕ) ≤ cofinite := by
        intro B hB
        rw [Ultrafilter.mem_coe, hW]
        have hBc : ν (Bᶜ ∩ A) = 0 :=
          hfin _ ((Filter.mem_cofinite.1 hB).subset Set.inter_subset_left)
        have hd : Disjoint (B ∩ A) (Bᶜ ∩ A) :=
          (disjoint_compl_right (a := B)).mono Set.inter_subset_left Set.inter_subset_left
        have := hadd _ _ hd
        rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter] at this
        omega
      refine ⟨J + 1, Fin.cons W W', Fin.cons (ν A) σ', ?_, ?_, ?_⟩
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hvar]
        rw [hvar'] at hσ
        omega
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simpa using hWfree
        · simpa using hco i
      · intro B
        rw [Fin.sum_univ_succ]
        change ν B = (open Classical in (if B ∈ W then ν A else 0))
          + ∑ x, open Classical in (if B ∈ W' x then σ' x else 0)
        rw [← hrep B]
        have hd : Disjoint (B ∩ A) (B \ A) :=
          Set.disjoint_sdiff_right.mono_left Set.inter_subset_right
        have h1 := hadd _ _ hd
        rw [Set.inter_union_diff] at h1
        have h2 : ν (B ∩ A) = open Classical in (if B ∈ W then ν A else 0) := by
          classical
          split_ifs with hm
          · exact (hW B).1 hm
          · rcases hat (B ∩ A) Set.inter_subset_right with h | h
            · exact h
            · exact absurd ((hW B).2 h) hm
        rw [h1, h2]
  exact key _ μ hadd hbd hfin rfl

end Atoms

/-! ## Limits along ultrafilters of bounded sequences -/

def Bdd (θ : ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ n, |θ n| ≤ C

lemma Bdd.add {θ θ' : ℕ → ℝ} (h : Bdd θ) (h' : Bdd θ') : Bdd (fun n => θ n + θ' n) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  exact ⟨C + C', fun n => (abs_add_le _ _).trans (add_le_add (hC n) (hC' n))⟩

noncomputable def ulim (W : Ultrafilter ℕ) (θ : ℕ → ℝ) : ℝ := limUnder (W : Filter ℕ) θ

lemma tendsto_ulim (W : Ultrafilter ℕ) {θ : ℕ → ℝ} {C : ℝ} (h : ∀ n, |θ n| ≤ C) :
    Tendsto θ (W : Filter ℕ) (𝓝 (ulim W θ)) := by
  have hK : IsCompact (Set.Icc (-C) C) := isCompact_Icc
  have hmem : ((W.map θ : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc (-C) C) := by
    rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact Filter.univ_mem' fun n => abs_le.1 (h n)
  obtain ⟨x, -, hx⟩ := hK.ultrafilter_le_nhds _ hmem
  have : Tendsto θ (W : Filter ℕ) (𝓝 x) := by
    rw [Tendsto]
    exact hx
  rw [ulim, this.limUnder_eq]
  exact this

lemma ulim_add (W : Ultrafilter ℕ) {θ θ' : ℕ → ℝ} (h : Bdd θ) (h' : Bdd θ') :
    ulim W (fun n => θ n + θ' n) = ulim W θ + ulim W θ' := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  exact ((tendsto_ulim W hC).add (tendsto_ulim W hC')).limUnder_eq

lemma abs_ulim_le (W : Ultrafilter ℕ) {θ : ℕ → ℝ} {C : ℝ} (h : ∀ n, |θ n| ≤ C) :
    |ulim W θ| ≤ C :=
  le_of_tendsto (tendsto_ulim W h).abs (Eventually.of_forall h)

lemma ulim_indicator (W : Ultrafilter ℕ) (B : Set ℕ) (a : ℝ) :
    ulim W (B.indicator fun _ => a) = open Classical in (if B ∈ W then a else 0) := by
  classical
  apply Tendsto.limUnder_eq
  split_ifs with h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with n hn
    simp [hn]
  · have h' : Bᶜ ∈ W := Ultrafilter.compl_mem_iff_notMem.2 h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h'] with n hn
    simp [Set.indicator_of_notMem hn]

/-! ## Characters of the sequence space -/

/-- An additive function on the bounded sequences into the circle which vanishes on the sequences
`≡ 0` modulo `1` in the limit and is small near `0` is a finite sum of ultrafilter limits. -/
lemma sequence_characters (Ψ : (ℕ → ℝ) → T) (ρ : ℝ) (hρ : 0 < ρ)
    (hadd : ∀ θ θ', Bdd θ → Bdd θ' → Ψ (fun n => θ n + θ' n) = Ψ θ + Ψ θ')
    (hint : ∀ p : ℕ → ℤ, Bdd (fun n => (p n : ℝ)) → Ψ (fun n => (p n : ℝ)) = 0)
    (hnull : ∀ θ, Bdd θ → Tendsto θ atTop (𝓝 0) → Ψ θ = 0)
    (hsmall : ∀ θ, (∀ n, |θ n| ≤ ρ) → ‖Ψ θ‖ ≤ 1 / 4)
    (N : ℕ) (hN : 1 ≤ N) (hNρ : 1 / (N : ℝ) ≤ ρ) :
    ∃ (J : ℕ) (W : Fin J → Ultrafilter ℕ) (σ : Fin J → ℤ),
      (∑ j, |σ j|) ≤ 2 * (N : ℤ) ∧ (∀ j, (W j : Filter ℕ) ≤ cofinite) ∧
      ∀ θ, Bdd θ → Ψ θ = ∑ j, σ j • ((ulim (W j) θ : ℝ) : T) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hBc : ∀ a : ℝ, Bdd (fun _ => a) := fun a => ⟨|a|, fun _ => le_rfl⟩
  have hBi : ∀ (B : Set ℕ) (a : ℝ), Bdd (B.indicator fun _ => a) := by
    intro B a
    refine ⟨|a|, fun n => ?_⟩
    by_cases h : n ∈ B
    · simp [h]
    · simp [Set.indicator_of_notMem h]
  have hzero : Ψ (fun _ => 0) = 0 := hnull _ (hBc 0) tendsto_const_nhds
  have hnsmul : ∀ (i : ℕ) (θ : ℕ → ℝ), Bdd θ → Ψ (fun n => (i : ℝ) * θ n) = i • Ψ θ := by
    intro i θ hθ
    induction i with
    | zero => simpa using hzero
    | succ i ih =>
      have hB : Bdd (fun n => (i : ℝ) * θ n) := by
        obtain ⟨C, hC⟩ := hθ
        exact ⟨i * C, fun n => by
          rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left (hC n) (Nat.cast_nonneg _)⟩
      have e : (fun n => ((i + 1 : ℕ) : ℝ) * θ n) = fun n => (i : ℝ) * θ n + θ n := by
        funext n; push_cast; ring
      rw [e, hadd _ _ hB hθ, ih, succ_nsmul]
  have hcont : ∀ (j : ℕ), 1 ≤ j → ∀ θ : ℕ → ℝ, (∀ n, |θ n| ≤ ρ / j) → ‖Ψ θ‖ ≤ 1 / (4 * j) := by
    intro j hj θ hθ
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
    refine norm_le_of_multiples _ j hj fun i _ hij => ?_
    rw [← hnsmul i θ ⟨_, hθ⟩]
    refine hsmall _ fun n => ?_
    rw [abs_mul, Nat.abs_cast]
    calc (i : ℝ) * |θ n| ≤ j * (ρ / j) := by
          apply mul_le_mul (by exact_mod_cast hij) (hθ n) (abs_nonneg _) hjpos.le
      _ = ρ := by field_simp
  have hmu : ∀ B : Set ℕ, ∃ z : ℤ, |(z : ℝ) / N| ≤ 1 / 4 ∧
      Ψ (B.indicator fun _ => 1 / (N : ℝ)) = (((z : ℝ) / N : ℝ) : T) := by
    intro B
    obtain ⟨c, hc, hcx⟩ := exists_rep (Ψ (B.indicator fun _ => 1 / (N : ℝ)))
    have h4 : |c| ≤ 1 / 4 := by
      have := hsmall (B.indicator fun _ => 1 / (N : ℝ)) (fun n => by
        by_cases h : n ∈ B
        · rw [Set.indicator_of_mem h, abs_of_nonneg (by positivity)]; exact hNρ
        · rw [Set.indicator_of_notMem h, abs_zero]; exact hρ.le)
      rwa [← hcx, norm_rep hc] at this
    have h1 : (((N : ℝ) * c : ℝ) : T) = 0 := by
      rw [← nsmul_eq_mul, AddCircle.coe_nsmul, hcx, ← hnsmul N _ (hBi B _)]
      have e : (fun n => (N : ℝ) * B.indicator (fun _ => 1 / (N : ℝ)) n)
          = fun n => ((open Classical in (if n ∈ B then (1 : ℤ) else 0) : ℤ) : ℝ) := by
        classical
        funext n
        by_cases h : n ∈ B
        · simp [h, hNpos.ne']
        · simp [h]
      rw [e]
      refine hint _ ⟨1, fun n => ?_⟩
      classical
      by_cases h : n ∈ B <;> simp [h]
    rw [AddCircle.coe_eq_zero_iff] at h1
    obtain ⟨z, hz⟩ := h1
    have hz' : (z : ℝ) / N = c := by
      have : (z : ℝ) = (N : ℝ) * c := by simpa using hz
      rw [this]; field_simp
    exact ⟨z, by rw [hz']; exact h4, by rw [hz', hcx]⟩
  choose μ hμb hμ using hmu
  have hμadd : ∀ B C : Set ℕ, Disjoint B C → μ (B ∪ C) = μ B + μ C := by
    intro B C hd
    have h1 : Ψ ((B ∪ C).indicator fun _ => 1 / (N : ℝ))
        = Ψ (B.indicator fun _ => 1 / (N : ℝ)) + Ψ (C.indicator fun _ => 1 / (N : ℝ)) := by
      rw [← hadd _ _ (hBi B _) (hBi C _), Set.indicator_union_of_disjoint hd]
    rw [hμ, hμ, hμ] at h1
    have h2 : (((μ (B ∪ C) : ℝ) / N - ((μ B : ℝ) / N + (μ C : ℝ) / N) : ℝ) : T) = 0 := by
      rw [AddCircle.coe_sub, AddCircle.coe_add, h1, sub_self]
    have h3 := eq_zero_of_coe h2 (by
      have a := abs_le.1 (hμb (B ∪ C))
      have b := abs_le.1 (hμb B)
      have c := abs_le.1 (hμb C)
      rw [abs_lt]
      constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2])
    have h4 : (μ (B ∪ C) : ℝ) = (μ B : ℝ) + μ C := by
      have := h3
      field_simp at this
      linarith
    exact_mod_cast h4
  have hμbd : ∀ B, |μ B| ≤ (N : ℤ) := by
    intro B
    have h1 := hμb B
    rw [abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos] at h1
    have h2 : |(μ B : ℝ)| ≤ (N : ℝ) := by linarith
    exact_mod_cast h2
  have hμfin : ∀ B : Set ℕ, B.Finite → μ B = 0 := by
    intro B hB
    have h1 : Ψ (B.indicator fun _ => 1 / (N : ℝ)) = 0 := by
      refine hnull _ (hBi B _) ?_
      refine tendsto_const_nhds.congr' ?_
      have : ∀ᶠ n in atTop, n ∉ B := by
        rw [← Nat.cofinite_eq_atTop]
        exact hB.eventually_cofinite_notMem
      filter_upwards [this] with n hn
      rw [Set.indicator_of_notMem hn]
    rw [hμ] at h1
    have h2 := eq_zero_of_coe h1 (lt_of_le_of_lt (hμb B) (by norm_num))
    rcases div_eq_zero_iff.1 h2 with h | h
    · exact_mod_cast h
    · exact absurd h hNpos.ne'
  obtain ⟨J, W, σ, hσ, hco, hrep⟩ := decomposition hμadd hμbd hμfin
  have hσN : (∑ j, |σ j|) ≤ 2 * (N : ℤ) := by
    refine hσ.trans ?_
    unfold var
    have h1 := top_le hμbd Set.univ
    have h2 := top_le (neg_bd hμbd) Set.univ
    omega
  refine ⟨J, W, σ, hσN, hco, ?_⟩
  set g : (ℕ → ℝ) → T := fun θ => Ψ θ - ∑ j, σ j • ((ulim (W j) θ : ℝ) : T) with hg
  have gadd : ∀ θ θ', Bdd θ → Bdd θ' → g (fun n => θ n + θ' n) = g θ + g θ' := by
    intro θ θ' h h'
    simp only [hg]
    rw [hadd θ θ' h h']
    have : (∑ j, σ j • ((ulim (W j) (fun n => θ n + θ' n) : ℝ) : T))
        = (∑ j, σ j • ((ulim (W j) θ : ℝ) : T)) + ∑ j, σ j • ((ulim (W j) θ' : ℝ) : T) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ulim_add (W j) h h', AddCircle.coe_add, smul_add]
    rw [this]
    abel
  have ghom : ∀ (k : ℕ), 1 ≤ k → ∀ B : Set ℕ, g (B.indicator fun _ => 1 / ((N : ℝ) * k)) = 0 := by
    intro k hk B
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    set a : ℝ := 1 / ((N : ℝ) * k) with ha
    have haρ : a ≤ ρ / k := by
      have : a = (1 / (N : ℝ)) / k := by rw [ha]; field_simp
      rw [this]
      exact div_le_div_of_nonneg_right hNρ hkpos.le
    have ha0 : 0 ≤ a := by positivity
    have h1 : ‖Ψ (B.indicator fun _ => a)‖ ≤ 1 / (4 * k) := by
      refine hcont k hk _ fun n => ?_
      by_cases h : n ∈ B
      · rw [Set.indicator_of_mem h, abs_of_nonneg ha0]; exact haρ
      · rw [Set.indicator_of_notMem h, abs_zero]; positivity
    obtain ⟨c, hc, hcx⟩ := exists_rep (Ψ (B.indicator fun _ => a))
    rw [← hcx, norm_rep hc] at h1
    have h2 : (((k : ℝ) * c : ℝ) : T) = (((μ B : ℝ) / N : ℝ) : T) := by
      rw [← nsmul_eq_mul, AddCircle.coe_nsmul, hcx, ← hnsmul k _ (hBi B a), ← hμ B]
      congr 1
      funext n
      by_cases h : n ∈ B
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, ha]
        field_simp
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    have h3 : (k : ℝ) * c - (μ B : ℝ) / N = 0 := by
      refine eq_zero_of_coe (by rw [AddCircle.coe_sub, h2, sub_self]) ?_
      have h4 : |(k : ℝ) * c| ≤ 1 / 4 := by
        rw [abs_mul, Nat.abs_cast]
        calc (k : ℝ) * |c| ≤ k * (1 / (4 * k)) := mul_le_mul_of_nonneg_left h1 hkpos.le
          _ = 1 / 4 := by field_simp
      have b := abs_le.1 (hμb B)
      have d := abs_le.1 h4
      rw [abs_lt]
      constructor <;> linarith [b.1, b.2, d.1, d.2]
    have h5 : c = (μ B : ℝ) * a := by
      have h6 : (k : ℝ) * c = (μ B : ℝ) / N := by linarith
      rw [ha]
      field_simp
      field_simp at h6
      linarith
    have h7 : (∑ j, σ j • ((ulim (W j) (B.indicator fun _ => a) : ℝ) : T))
        = (((μ B : ℝ) * a : ℝ) : T) := by
      classical
      have e : ∀ j, σ j • ((ulim (W j) (B.indicator fun _ => a) : ℝ) : T)
          = ((((if B ∈ W j then σ j else 0 : ℤ) : ℝ) * a : ℝ) : T) := by
        intro j
        rw [ulim_indicator, ← AddCircle.coe_zsmul, zsmul_eq_mul]
        congr 1
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun j _ => e j]
      have e2 : ∀ f : Fin J → ℝ, (∑ j, ((f j : ℝ) : T)) = (((∑ j, f j) : ℝ) : T) := fun f =>
        (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) f Finset.univ).symm
      rw [e2]
      congr 1
      rw [← Finset.sum_mul, ← Int.cast_sum]
      congr 2
      rw [hrep B]
    show Ψ (B.indicator fun _ => a) - _ = 0
    rw [h7, ← hcx, h5, sub_self]
  intro θ hθ
  have hmain : g θ = 0 := by
    apply eq_zero_of_norm_small
    intro i hi
    have hipos : (0 : ℝ) < i := by exact_mod_cast hi
    -- a grid of mesh `1 / (N k)` with `k` large
    set k : ℕ := i * (16 * N * N + 1) with hk
    have hk1 : 1 ≤ k := by
      rw [hk]
      exact Nat.mul_pos hi (Nat.succ_pos _)
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    set a : ℝ := 1 / ((N : ℝ) * k) with ha
    have hapos : 0 < a := by positivity
    set p : ℕ → ℤ := fun n => ⌊θ n / a⌋ with hp
    obtain ⟨C, hC⟩ := hθ
    have hpfin : (Set.range p).Finite := by
      refine (Set.finite_Icc ⌊-C / a⌋ ⌊C / a⌋).subset ?_
      rintro _ ⟨n, rfl⟩
      have := abs_le.1 (hC n)
      exact ⟨Int.floor_le_floor (div_le_div_of_nonneg_right this.1 hapos.le),
        Int.floor_le_floor (div_le_div_of_nonneg_right this.2 hapos.le)⟩
    have gsmul : ∀ (z : ℤ) (B : Set ℕ), g (B.indicator fun _ => (z : ℝ) * a) = 0 := by
      intro z B
      have g0 : g (fun _ => 0) = 0 := by
        have h := gadd _ _ (hBc 0) (hBc 0)
        simp only [add_zero] at h
        exact left_eq_add.1 h
      have gnat : ∀ m : ℕ, g (B.indicator fun _ => (m : ℝ) * a) = 0 := by
        intro m
        induction m with
        | zero =>
          have : (B.indicator fun _ => ((0 : ℕ) : ℝ) * a) = fun _ => 0 := by
            funext n; simp
          rw [this, g0]
        | succ m ih =>
          have e : (B.indicator fun _ => ((m + 1 : ℕ) : ℝ) * a)
              = fun n => B.indicator (fun _ => (m : ℝ) * a) n + B.indicator (fun _ => a) n := by
            funext n
            by_cases h : n ∈ B
            · simp only [Set.indicator_of_mem h]; push_cast; ring
            · simp only [Set.indicator_of_notMem h, add_zero]
          rw [e, gadd _ _ (hBi B _) (hBi B _), ih, ha, ghom k hk1 B, add_zero]
      obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg z
      · simpa using gnat m
      · have h := gadd (B.indicator fun _ => (m : ℝ) * a)
          (B.indicator fun _ => ((-(m : ℤ) : ℤ) : ℝ) * a) (hBi B _) (hBi B _)
        have e : (fun n => B.indicator (fun _ => (m : ℝ) * a) n
            + B.indicator (fun _ => ((-(m : ℤ) : ℤ) : ℝ) * a) n) = fun _ => 0 := by
          funext n
          by_cases hm : n ∈ B
          · simp only [Set.indicator_of_mem hm]; push_cast; ring
          · simp only [Set.indicator_of_notMem hm, add_zero]
        rw [e, g0, gnat m, zero_add] at h
        exact h.symm
    have gstep : ∀ F : Finset ℤ,
        g (({n | p n ∈ F} : Set ℕ).indicator fun n => (p n : ℝ) * a) = 0 ∧
        Bdd (({n | p n ∈ F} : Set ℕ).indicator fun n => (p n : ℝ) * a) := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        have e : (({n | p n ∈ (∅ : Finset ℤ)} : Set ℕ).indicator fun n => (p n : ℝ) * a)
            = fun _ => 0 := by
          funext n; simp
        rw [e]
        refine ⟨?_, hBc 0⟩
        have := gsmul 0 ∅
        simpa using this
      | insert z F hz ih =>
        have e : (({n | p n ∈ insert z F} : Set ℕ).indicator fun n => (p n : ℝ) * a)
            = fun n => ({n | p n = z} : Set ℕ).indicator (fun _ => (z : ℝ) * a) n
              + ({n | p n ∈ F} : Set ℕ).indicator (fun n => (p n : ℝ) * a) n := by
          funext n
          by_cases h1 : p n = z
          · have h2 : p n ∉ F := by rw [h1]; exact hz
            rw [Set.indicator_of_mem (show n ∈ {n | p n ∈ insert z F} by
                simp [h1]),
              Set.indicator_of_mem (show n ∈ {n | p n = z} from h1),
              Set.indicator_of_notMem (show n ∉ {n | p n ∈ F} from h2), add_zero, h1]
          · rw [Set.indicator_of_notMem (show n ∉ {n | p n = z} from h1), zero_add]
            by_cases h2 : p n ∈ F
            · rw [Set.indicator_of_mem (show n ∈ {n | p n ∈ insert z F} from
                  Finset.mem_insert_of_mem h2),
                Set.indicator_of_mem (show n ∈ {n | p n ∈ F} from h2)]
            · rw [Set.indicator_of_notMem (show n ∉ {n | p n ∈ insert z F} by
                  simp [h1, h2]),
                Set.indicator_of_notMem (show n ∉ {n | p n ∈ F} from h2)]
        rw [e]
        refine ⟨?_, (hBi _ _).add ih.2⟩
        rw [gadd _ _ (hBi _ _) ih.2, gsmul, ih.1, add_zero]
    have hstepfn : g (fun n => (p n : ℝ) * a) = 0 ∧ Bdd (fun n => (p n : ℝ) * a) := by
      have e : (({n | p n ∈ hpfin.toFinset} : Set ℕ).indicator fun n => (p n : ℝ) * a)
          = fun n => (p n : ℝ) * a := by
        funext n
        refine Set.indicator_of_mem ?_ _
        show p n ∈ hpfin.toFinset
        rw [Set.Finite.mem_toFinset]
        exact ⟨n, rfl⟩
      have := gstep hpfin.toFinset
      rwa [e] at this
    set δ : ℕ → ℝ := fun n => θ n - (p n : ℝ) * a with hδ
    have hδa : ∀ n, |δ n| ≤ a := by
      intro n
      have h1 := Int.floor_le (θ n / a)
      have h2 := Int.lt_floor_add_one (θ n / a)
      rw [le_div_iff₀ hapos] at h1
      rw [div_lt_iff₀ hapos] at h2
      have h3 : δ n = θ n - (⌊θ n / a⌋ : ℝ) * a := rfl
      rw [h3, abs_le]
      constructor <;> nlinarith
    have hδB : Bdd δ := ⟨a, hδa⟩
    have hsplit : g θ = g δ := by
      have e : θ = fun n => (p n : ℝ) * a + δ n := by
        funext n; simp [hδ]
      conv_lhs => rw [e]
      rw [gadd _ _ hstepfn.2 hδB, hstepfn.1, zero_add]
    have haρ : a ≤ ρ / (4 * i : ℕ) := by
      have h1 : (4 * i : ℝ) ≤ k := by
        have : 4 * i ≤ k := by
          rw [hk, mul_comm 4 i]
          refine Nat.mul_le_mul_left i ?_
          have : 1 ≤ N * N := Nat.mul_pos hN hN
          nlinarith
        exact_mod_cast this
      have h2 : a = (1 / (N : ℝ)) / k := by rw [ha]; field_simp
      rw [h2]
      push_cast
      exact div_le_div₀ hρ.le hNρ (by positivity) h1
    have hΨ : ‖Ψ δ‖ ≤ 1 / (4 * ((4 * i : ℕ) : ℝ)) :=
      hcont (4 * i) (by omega) δ fun n => (hδa n).trans haρ
    have hsum : ‖∑ j, σ j • ((ulim (W j) δ : ℝ) : T)‖ ≤ 1 / (8 * i) := by
      have h1 : ∀ j, ‖σ j • ((ulim (W j) δ : ℝ) : T)‖ ≤ |(σ j : ℝ)| * a := by
        intro j
        rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
        refine (norm_coe_le _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_ulim_le _ hδa) (abs_nonneg _)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => h1 j).trans ?_)
      rw [← Finset.sum_mul]
      have h2 : (∑ j, |(σ j : ℝ)|) ≤ 2 * N := by exact_mod_cast hσN
      refine (mul_le_mul_of_nonneg_right h2 hapos.le).trans ?_
      have h3 : (16 * N * N * i : ℝ) ≤ k := by
        have : 16 * N * N * i ≤ k := by
          rw [hk, mul_comm (16 * N * N) i]
          exact Nat.mul_le_mul_left i (Nat.le_succ _)
        exact_mod_cast this
      rw [ha, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have h6 : (16 * i : ℝ) ≤ k := by
        refine le_trans ?_ h3
        have hNN : (1 : ℝ) ≤ N * N := one_le_mul_of_one_le_of_one_le h4 h4
        have := mul_le_mul_of_nonneg_right hNN (show (0 : ℝ) ≤ 16 * i by positivity)
        linarith
      have h5 := mul_le_mul_of_nonneg_left h6 hNpos.le
      linarith
    rw [hsplit]
    refine (norm_sub_le _ _).trans ((add_le_add hΨ hsum).trans ?_)
    push_cast
    have : (1 : ℝ) / (4 * (4 * i)) + 1 / (8 * i) = (3 / 4) * (1 / (4 * i)) := by
      field_simp
      ring
    rw [this]
    have : (0 : ℝ) ≤ 1 / (4 * i) := by positivity
    linarith
  exact sub_eq_zero.1 hmain

/-! ## The characters -/

theorem characters {s r : ℕ → ℕ} (h0 : 2 ≤ s 0) (hs : ∀ n, s (n + 1) = r n * s n)
    (h8 : ∀ n, 8 ≤ r n) (hr : Tendsto r atTop atTop) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) :
    ∃ M : ℕ, ∀ φ : ℝ →+ T,
      (∀ y : ℝ, |y| ≤ η → (∀ n, ‖((y * s n : ℝ) : T)‖ ≤ η) → ‖φ y‖ ≤ 1 / 4) →
      ∃ (t₀ : ℝ) (m : ℕ → ℤ) (K J : ℕ) (W : Fin J → Ultrafilter ℕ) (σ : Fin J → ℤ),
        |t₀| ≤ (s 1 : ℝ) / 2 ∧ (∑ k ∈ Finset.range K, |m k|) ≤ (M : ℤ) ∧
        (∑ j, |σ j|) ≤ (M : ℤ) ∧ (∀ j, (W j : Filter ℕ) ≤ cofinite) ∧
        ∀ y : ℝ, φ y =
          (((t₀ + ∑ k ∈ Finset.range K, (m k : ℝ) * s (k + 1)) * y : ℝ) : T)
            + ∑ j, σ j • limUnder (W j : Filter ℕ) (fun n => ((y * s n : ℝ) : T)) := by
  have hp : ∀ k, (0 : ℝ) < s k := fun k => by exact_mod_cast s_pos h0 hs h8 k
  have hrp : ∀ k, (0 : ℝ) < r k := fun k => by
    have : 0 < r k := by have := h8 k; omega
    exact_mod_cast this
  have hsr : ∀ k, (s (k + 1) : ℝ) = (r k : ℝ) * s k := fun k => by rw [hs k]; push_cast; rfl
  have hrR : ∀ R : ℝ, ∃ k0 : ℕ, ∀ k, k0 ≤ k → R ≤ r k := by
    intro R
    have : Tendsto (fun k => (r k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
    exact eventually_atTop.1 (this.eventually_ge_atTop R)
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = η / 2 := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨k1, hk1⟩ := hrR (1 / ρ)
  obtain ⟨M1, hM1⟩ : ∃ x : ℕ,
      x = (∑ k ∈ Finset.range k1, (r (k + 1) + 1)) + ⌈1 / ρ⌉₊ := ⟨_, rfl⟩
  obtain ⟨η2, hη2⟩ : ∃ x : ℝ, x = min (η / 4) (1 / (16 * ((s 1 : ℝ) + M1 + 1))) := ⟨_, rfl⟩
  have hq : (0 : ℝ) < 16 * ((s 1 : ℝ) + M1 + 1) := by
    have h1 : (0 : ℝ) ≤ s 1 := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ M1 := Nat.cast_nonneg _
    linarith
  have hη2pos : 0 < η2 := by
    rw [hη2]
    exact lt_min (by linarith) (one_div_pos.2 hq)
  have hη2a : η2 ≤ η / 4 := by rw [hη2]; exact min_le_left _ _
  have hη2b : η2 ≤ 1 / (16 * ((s 1 : ℝ) + M1 + 1)) := by rw [hη2]; exact min_le_right _ _
  obtain ⟨N, hNdef⟩ : ∃ x : ℕ, x = ⌈4 / η2⌉₊ := ⟨_, rfl⟩
  have hN : 1 ≤ N := by rw [hNdef]; exact Nat.ceil_pos.2 (div_pos (by norm_num) hη2pos)
  have hNρ : 1 / (N : ℝ) ≤ η2 / 4 := by
    have h1 : 4 / η2 ≤ N := by rw [hNdef]; exact Nat.le_ceil _
    have h2 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ h2]
    rw [div_le_iff₀ hη2pos] at h1
    nlinarith
  refine ⟨M1 + 2 * N, fun φ hφ => ?_⟩
  -- small multiples
  have small : ∀ (j : ℕ), 1 ≤ j → ∀ y : ℝ, |y| ≤ η / j →
      (∀ n, ‖((y * s n : ℝ) : T)‖ ≤ η / j) → ‖φ y‖ ≤ 1 / (4 * j) := by
    intro j hj y hy hyn
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
    refine norm_le_of_multiples _ j hj fun i _ hij => ?_
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    have hmul : (i : ℝ) * (η / j) ≤ η := by
      calc (i : ℝ) * (η / j) ≤ j * (η / j) := mul_le_mul_of_nonneg_right hij' (by positivity)
        _ = η := by field_simp
    rw [← map_nsmul]
    refine hφ _ ?_ fun n => ?_
    · rw [nsmul_eq_mul, abs_mul, Nat.abs_cast]
      exact (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)).trans hmul
    · have e : (((i • y) * s n : ℝ) : T) = i • ((y * s n : ℝ) : T) := by
        rw [← AddCircle.coe_nsmul, smul_mul_assoc]
      rw [e]
      refine norm_nsmul_le.trans ?_
      exact (mul_le_mul_of_nonneg_left (hyn n) (Nat.cast_nonneg _)).trans hmul
  -- the values at `1 / s (k+1)`
  have hrep : ∀ k, ∃ b : ℝ, |b| ≤ 1 / 2 ∧ (b : T) = φ (1 / s (k + 1)) := fun k => exists_rep _
  choose b hb hbφ using hrep
  set Nk : ℕ → ℕ := fun k => ⌊ρ * r k⌋₊ with hNk
  have hNk1 : ∀ k, k1 ≤ k → 1 ≤ Nk k ∧ ρ * r k ≤ 2 * (Nk k : ℝ) := by
    intro k hk
    have h1 : 1 ≤ ρ * r k := by
      have := hk1 k hk
      rw [div_le_iff₀ hρpos] at this
      linarith
    have h2 : 1 ≤ Nk k := Nat.le_floor (by simpa using h1)
    refine ⟨h2, ?_⟩
    have h3 : ρ * r k < (Nk k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h4 : (1 : ℝ) ≤ Nk k := by exact_mod_cast h2
    linarith
  have hNkle : ∀ k, (Nk k : ℝ) ≤ ρ * r k := fun k =>
    Nat.floor_le (mul_nonneg hρpos.le (hrp k).le)
  -- points built from finitely many coefficients
  have point : ∀ (G : Finset ℕ) (c : ℕ → ℤ), (∀ k, k ∉ G → c k = 0) →
      (∀ k, |(c k : ℝ)| ≤ ρ * r k) →
      ‖∑ k ∈ G, c k • φ (1 / s (k + 1))‖ ≤ 1 / 4 := by
    intro G c hG hc
    obtain ⟨-, hy, hyn⟩ := tail h0 hs h8 c ρ hρpos.le hc
    have hfin : (∑' k, (c k : ℝ) / s (k + 1)) = ∑ k ∈ G, (c k : ℝ) / s (k + 1) :=
      tsum_eq_sum fun k hk => by rw [hG k hk]; simp
    have hmap : φ (∑ k ∈ G, (c k : ℝ) / s (k + 1)) = ∑ k ∈ G, c k • φ (1 / s (k + 1)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← map_zsmul, zsmul_eq_mul, mul_one_div]
    rw [← hmap, ← hfin]
    refine hφ _ (hy.trans ?_) fun n => ?_
    · rw [hρ]; linarith
    obtain ⟨z, hz⟩ := hyn n
    refine (norm_coe_sub_int _ z).trans ?_
    have h1 : |(c n : ℝ) / r n| ≤ ρ := by
      rw [abs_div, abs_of_pos (hrp n), div_le_iff₀ (hrp n)]
      exact hc n
    have h2 : ρ * (8 / 7) / r n ≤ ρ / 7 := by
      have h8' : (8 : ℝ) ≤ r n := by exact_mod_cast h8 n
      rw [div_le_iff₀ (hrp n)]
      nlinarith
    have h3 := abs_add_le ((∑' k, (c k : ℝ) / s (k + 1)) * s n - z - (c n : ℝ) / r n)
      ((c n : ℝ) / r n)
    rw [sub_add_cancel] at h3
    linarith [hρ]
  have hbN : ∀ k, k1 ≤ k → |b k| ≤ 1 / (4 * (Nk k : ℝ)) := by
    intro k hk
    have h1 : ‖φ (1 / s (k + 1))‖ ≤ 1 / (4 * (Nk k : ℝ)) := by
      refine norm_le_of_multiples _ (Nk k) (hNk1 k hk).1 fun i _ hij => ?_
      have := point {k} (fun j => if j = k then (i : ℤ) else 0)
        (fun j hj => if_neg (by simpa using hj)) (fun j => by
          split_ifs with h
          · subst h
            rw [Int.cast_natCast, Nat.abs_cast]
            exact (show (i : ℝ) ≤ Nk j by exact_mod_cast hij).trans (hNkle j)
          · simpa using mul_nonneg hρpos.le (hrp j).le)
      simpa using this
    rwa [← hbφ k, norm_rep (hb k)] at h1
  have hsumF : ∀ F : Finset ℕ, (∀ k ∈ F, k1 ≤ k) → (∑ k ∈ F, (Nk k : ℝ) * |b k|) ≤ 1 / 4 := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; norm_num
    | insert a F ha ih =>
      intro hF
      have haF : k1 ≤ a := hF a (Finset.mem_insert_self _ _)
      have hF' : ∀ k ∈ F, k1 ≤ k := fun k hk => hF k (Finset.mem_insert_of_mem hk)
      have hS := ih hF'
      have hba : |b a| ≤ 1 / 4 := by
        refine (hbN a haF).trans ?_
        have : (1 : ℝ) ≤ Nk a := by exact_mod_cast (hNk1 a haF).1
        apply one_div_le_one_div_of_le (by norm_num)
        linarith
      have step : ∀ i : ℕ, i ≤ Nk a →
          (∑ k ∈ F, (Nk k : ℝ) * |b k|) + i * |b a| ≤ 1 / 4 := by
        intro i
        induction i with
        | zero => intro _; simpa using hS
        | succ i ihi =>
          intro hi
          have hprev := ihi (by omega)
          set sg : ℕ → ℤ := fun k => if 0 ≤ b k then 1 else -1 with hsg
          have hsgb : ∀ k, (sg k : ℝ) * b k = |b k| := by
            intro k
            by_cases h : 0 ≤ b k
            · simp [hsg, h, abs_of_nonneg h]
            · simp [hsg, h, abs_of_neg (not_le.1 h)]
          have hsga : ∀ k, |(sg k : ℝ)| = 1 := by
            intro k
            by_cases h : 0 ≤ b k <;> simp [hsg, h]
          set c : ℕ → ℤ := fun k =>
            if k = a then sg a * ((i + 1 : ℕ) : ℤ) else if k ∈ F then sg k * (Nk k : ℤ) else 0
            with hcdef
          have hcv := point (insert a F) c
            (fun k hk => by
              rw [Finset.mem_insert, not_or] at hk
              simp [hcdef, hk.1, hk.2])
            (fun k => by
              simp only [hcdef]
              split_ifs with h1 h2
              · subst h1
                rw [Int.cast_mul, abs_mul, hsga, one_mul, Int.cast_natCast, Nat.abs_cast]
                exact (show ((i + 1 : ℕ) : ℝ) ≤ Nk k by exact_mod_cast hi).trans (hNkle k)
              · rw [Int.cast_mul, abs_mul, hsga, one_mul, Int.cast_natCast, Nat.abs_cast]
                exact hNkle k
              · simpa using mul_nonneg hρpos.le (hrp k).le)
          have hval : (∑ k ∈ insert a F, c k • φ (1 / s (k + 1)))
              = ((((∑ k ∈ F, (Nk k : ℝ) * |b k|) + ((i + 1 : ℕ) : ℝ) * |b a|) : ℝ) : T) := by
            have e1 : ∀ k, c k • φ (1 / s (k + 1)) = ((((c k : ℝ) * b k) : ℝ) : T) := by
              intro k
              rw [← hbφ k, ← AddCircle.coe_zsmul, zsmul_eq_mul]
            rw [Finset.sum_congr rfl fun k _ => e1 k]
            have e2 : ∀ f : ℕ → ℝ, (∑ k ∈ insert a F, ((f k : ℝ) : T))
                = (((∑ k ∈ insert a F, f k) : ℝ) : T) := fun f =>
              (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) f _).symm
            rw [e2, Finset.sum_insert ha]
            congr 1
            rw [add_comm]
            congr 1
            · refine Finset.sum_congr rfl fun k hk => ?_
              have hka : k ≠ a := fun h => ha (h ▸ hk)
              simp only [hcdef, if_neg hka, if_pos hk]
              rw [← hsgb k]
              push_cast
              ring
            · simp only [hcdef, if_pos]
              rw [← hsgb a]
              push_cast
              ring
          rw [hval] at hcv
          have hnn : 0 ≤ (∑ k ∈ F, (Nk k : ℝ) * |b k|) + ((i + 1 : ℕ) : ℝ) * |b a| :=
            add_nonneg (Finset.sum_nonneg fun k _ => by positivity) (by positivity)
          have hhalf : abs ((∑ k ∈ F, (Nk k : ℝ) * |b k|) + ((i + 1 : ℕ) : ℝ) * |b a|) ≤ 1 / 2 := by
            rw [abs_of_nonneg hnn]
            have : ((i + 1 : ℕ) : ℝ) * |b a| = (i : ℝ) * |b a| + |b a| := by push_cast; ring
            rw [this]
            linarith
          rwa [norm_rep hhalf, abs_of_nonneg hnn] at hcv
      have := step (Nk a) le_rfl
      rw [Finset.sum_insert ha]
      linarith
  have hsumr : ∀ F : Finset ℕ, (∀ k ∈ F, k1 ≤ k) → (∑ k ∈ F, (r k : ℝ) * |b k|) ≤ 1 / (2 * ρ) := by
    intro F hF
    have h1 : (∑ k ∈ F, ρ * ((r k : ℝ) * |b k|)) ≤ ∑ k ∈ F, 2 * ((Nk k : ℝ) * |b k|) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have := mul_le_mul_of_nonneg_right (hNk1 k (hF k hk)).2 (abs_nonneg (b k))
      nlinarith
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
    have h2 := hsumF F hF
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  -- the integers `m k`
  have hm : ∀ k, ∃ m : ℤ, (m : ℝ) = (r (k + 1) : ℝ) * b (k + 1) - b k := by
    intro k
    have h1 : (((r (k + 1) : ℝ) * b (k + 1) - b k : ℝ) : T) = 0 := by
      rw [AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul, hbφ, hbφ, ← map_nsmul,
        sub_eq_zero]
      congr 1
      rw [nsmul_eq_mul, hsr (k + 1)]
      have := (hrp (k + 1)).ne'
      field_simp
    rw [AddCircle.coe_eq_zero_iff] at h1
    obtain ⟨m, hm⟩ := h1
    exact ⟨m, by simpa using hm⟩
  choose m hm using hm
  have hmsmall : ∀ k, |(m k : ℝ)| ≤ (r (k + 1) : ℝ) + 1 := by
    intro k
    rw [hm k]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, Nat.abs_cast]
    have h1 := mul_le_mul_of_nonneg_left (hb (k + 1)) (hrp (k + 1)).le
    have h2 := hb k
    have h3 := (hrp (k + 1)).le
    linarith
  have hmbig : ∀ k, k1 ≤ k → |(m k : ℝ)| ≤ (4 / 3) * ((r (k + 1) : ℝ) * |b (k + 1)|) := by
    intro k hk
    by_cases h : m k = 0
    · rw [h]
      simp only [Int.cast_zero, abs_zero]
      positivity
    have h1 : (1 : ℝ) ≤ |(m k : ℝ)| := by exact_mod_cast Int.one_le_abs h
    have h2 : |b k| ≤ 1 / 4 := by
      refine (hbN k hk).trans ?_
      have : (1 : ℝ) ≤ Nk k := by exact_mod_cast (hNk1 k hk).1
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    have h3 : |(m k : ℝ)| ≤ (r (k + 1) : ℝ) * |b (k + 1)| + |b k| := by
      rw [hm k]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, Nat.abs_cast]
    linarith
  have hmsum : ∀ K, (∑ k ∈ Finset.range K, |m k|) ≤ (M1 : ℤ) := by
    intro K
    have h1 : (∑ k ∈ Finset.range K, |(m k : ℝ)|) ≤ (M1 : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range K) (fun k => k < k1)]
      have hA : (∑ k ∈ (Finset.range K).filter (fun k => k < k1), |(m k : ℝ)|)
          ≤ ∑ k ∈ Finset.range k1, ((r (k + 1) : ℝ) + 1) := by
        refine (Finset.sum_le_sum fun k _ => hmsmall k).trans ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
          (fun k _ _ => by positivity)
        exact Finset.mem_range.2 (Finset.mem_filter.1 hk).2
      have hB : (∑ k ∈ (Finset.range K).filter (fun k => ¬k < k1), |(m k : ℝ)|) ≤ 1 / ρ := by
        set F := (Finset.range K).filter (fun k => ¬k < k1) with hF
        have h2 : (∑ k ∈ F, |(m k : ℝ)|)
            ≤ (4 / 3) * ∑ k ∈ F, (r (k + 1) : ℝ) * |b (k + 1)| := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk => hmbig k ?_
          exact not_lt.1 (Finset.mem_filter.1 hk).2
        have h3 : (∑ k ∈ F, (r (k + 1) : ℝ) * |b (k + 1)|) ≤ 1 / (2 * ρ) := by
          have h4 := hsumr (F.map (addRightEmbedding 1)) (fun k hk => by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hk
            have := not_lt.1 (Finset.mem_filter.1 hj).2
            simp only [addRightEmbedding_apply]
            omega)
          rw [Finset.sum_map] at h4
          exact h4
        have h5 : (4 / 3) * (1 / (2 * ρ)) ≤ 1 / ρ := by
          have : (4 / 3) * (1 / (2 * ρ)) = (2 / 3) * (1 / ρ) := by ring
          rw [this]
          have : (0 : ℝ) ≤ 1 / ρ := by positivity
          linarith
        linarith
      have hC : 1 / ρ ≤ (⌈1 / ρ⌉₊ : ℝ) := Nat.le_ceil _
      rw [hM1]
      push_cast
      linarith
    exact_mod_cast h1
  have hmfin : ∃ K, ∀ k, K ≤ k → m k = 0 := by
    have hfin : {k | m k ≠ 0}.Finite := by
      by_contra hinf
      obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (M1 + 1)
      obtain ⟨K, hK⟩ := F.exists_nat_subset_range
      have h1 : (F.card : ℤ) ≤ ∑ k ∈ F, |m k| := by
        have : ∀ k ∈ F, (1 : ℤ) ≤ |m k| := fun k hk => Int.one_le_abs (hF hk)
        simpa using Finset.sum_le_sum this
      have h2 : (∑ k ∈ F, |m k|) ≤ ∑ k ∈ Finset.range K, |m k| :=
        Finset.sum_le_sum_of_subset_of_nonneg hK fun k _ _ => abs_nonneg _
      have h3 := hmsum K
      rw [hcard] at h1
      push_cast at h1
      omega
    obtain ⟨K, hK⟩ := hfin.bddAbove
    refine ⟨K + 1, fun k hk => ?_⟩
    by_contra h
    have : k ≤ K := hK h
    omega
  obtain ⟨K, hK⟩ := hmfin
  set t₀ : ℝ := (s 1 : ℝ) * b 0 with ht₀
  set t : ℝ := t₀ + ∑ k ∈ Finset.range K, (m k : ℝ) * s (k + 1) with ht
  have hrec : ∀ k, (s (k + 1) : ℝ) * b k = t₀ + ∑ j ∈ Finset.range k, (m j : ℝ) * s (j + 1) := by
    intro k
    induction k with
    | zero => simp [ht₀]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, hm k, hsr (k + 1)]
      ring
  have hbt : ∀ k, φ (1 / s (k + 1)) = ((t / s (k + 1) : ℝ) : T) := by
    intro k
    have h1 : ∃ z : ℤ, t / s (k + 1) - b k = z := by
      have h2 : t - (s (k + 1) : ℝ) * b k = ∑ j ∈ Finset.Ico k K, (m j : ℝ) * s (j + 1) := by
        rw [hrec k, ht]
        by_cases h : k ≤ K
        · rw [← Finset.sum_range_add_sum_Ico _ h]
          ring
        · have h' : K ≤ k := (not_le.1 h).le
          rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty,
            ← Finset.sum_range_add_sum_Ico _ h']
          have : (∑ j ∈ Finset.Ico K k, (m j : ℝ) * s (j + 1)) = 0 :=
            Finset.sum_eq_zero fun j hj => by
              rw [hK j (Finset.mem_Ico.1 hj).1]; simp
          rw [this]
          ring
      have h3 : ∀ j ∈ Finset.Ico k K, ∃ q : ℤ, (m j : ℝ) * s (j + 1) = (q : ℝ) * s (k + 1) := by
        intro j hj
        obtain ⟨q, hq⟩ := s_dvd hs (m := k + 1) (n := j + 1)
          (by have := (Finset.mem_Ico.1 hj).1; omega)
        refine ⟨m j * q, ?_⟩
        rw [hq]
        push_cast
        ring
      choose! q hq using h3
      refine ⟨∑ j ∈ Finset.Ico k K, q j, ?_⟩
      rw [Finset.sum_congr rfl hq, ← Finset.sum_mul] at h2
      have h4 := (hp (k + 1)).ne'
      push_cast
      field_simp
      linear_combination h2
    obtain ⟨z, hz⟩ := h1
    rw [← hbφ k]
    have : t / s (k + 1) = b k + z := by linarith
    rw [this, AddCircle.coe_add, coe_int, add_zero]
  -- the remainder `ψ`
  set ψ : ℝ →+ T := φ - (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
    (AddMonoidHom.mulLeft t) with hψ
  have hψv : ∀ y, ψ y = φ y - ((t * y : ℝ) : T) := fun y => rfl
  have hψ1 : ∀ k, ψ (1 / s (k + 1)) = 0 := by
    intro k
    rw [hψv, hbt k, mul_one_div, sub_self]
  have hψD : ∀ (p : ℤ) (n : ℕ), ψ ((p : ℝ) / s n) = 0 := by
    intro p n
    have h1 : ∀ n, ψ (1 / s n) = 0 := by
      intro n
      cases n with
      | zero =>
        have e : (1 : ℝ) / s 0 = (r 0) • (1 / (s 1 : ℝ)) := by
          rw [nsmul_eq_mul, hsr 0]
          have := (hrp 0).ne'
          have := (hp 0).ne'
          field_simp
        rw [e, map_nsmul, hψ1 0, smul_zero]
      | succ n => exact hψ1 n
    have e : (p : ℝ) / s n = p • (1 / (s n : ℝ)) := by rw [zsmul_eq_mul, mul_one_div]
    rw [e, map_zsmul, h1 n, smul_zero]
  have ht₀le : |t₀| ≤ (s 1 : ℝ) / 2 := by
    rw [ht₀, abs_mul, Nat.abs_cast]
    have := mul_le_mul_of_nonneg_left (hb 0) (hp 1).le
    linarith
  have hψsmall : ∀ y : ℝ, |y| ≤ η2 → (∀ n, ‖((y * s n : ℝ) : T)‖ ≤ η2) → ‖ψ y‖ ≤ 1 / 4 := by
    intro y hy hyn
    have h1 : ‖φ y‖ ≤ 1 / 16 := by
      have := small 4 (by norm_num) y (by push_cast; exact hy.trans hη2a)
        (fun n => by push_cast; exact (hyn n).trans hη2a)
      refine this.trans (le_of_eq ?_)
      norm_num
    have h2 : ‖((t * y : ℝ) : T)‖ ≤ 1 / 16 := by
      have e : ((t * y : ℝ) : T) = ((t₀ * y : ℝ) : T)
          + ∑ k ∈ Finset.range K, m k • ((y * s (k + 1) : ℝ) : T) := by
        have e1 : ∀ k, m k • ((y * s (k + 1) : ℝ) : T)
            = (((m k : ℝ) * s (k + 1) * y : ℝ) : T) := by
          intro k
          rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
          congr 1
          ring
        have e2 : ∀ f : ℕ → ℝ, (∑ k ∈ Finset.range K, ((f k : ℝ) : T))
            = (((∑ k ∈ Finset.range K, f k) : ℝ) : T) := fun f =>
          (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) f _).symm
        rw [Finset.sum_congr rfl fun k _ => e1 k, e2, ← AddCircle.coe_add, ← Finset.sum_mul,
          ← add_mul]
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have h3 : ‖((t₀ * y : ℝ) : T)‖ ≤ (s 1 : ℝ) / 2 * η2 := by
        refine (norm_coe_le _).trans ?_
        rw [abs_mul]
        exact mul_le_mul ht₀le hy (abs_nonneg _) (by positivity)
      have h4 : ‖∑ k ∈ Finset.range K, m k • ((y * s (k + 1) : ℝ) : T)‖ ≤ (M1 : ℝ) * η2 := by
        refine (norm_sum_le _ _).trans ?_
        have h5 : ∀ k ∈ Finset.range K, ‖m k • ((y * s (k + 1) : ℝ) : T)‖
            ≤ |(m k : ℝ)| * η2 := by
          intro k _
          refine (norm_zsmul_le _ _).trans ?_
          rw [Int.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hyn _) (abs_nonneg _)
        refine (Finset.sum_le_sum h5).trans ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmsum K) hη2pos.le
      have h6 := hη2b
      rw [le_div_iff₀ hq] at h6
      have h7 := mul_nonneg hη2pos.le (hp 1).le
      linarith
    rw [hψv]
    exact (norm_sub_le _ _).trans (by linarith)
  have hψmul : ∀ (j : ℕ), 1 ≤ j → ∀ y : ℝ, |y| ≤ η2 / j →
      (∀ n, ‖((y * s n : ℝ) : T)‖ ≤ η2 / j) → ‖ψ y‖ ≤ 1 / (4 * j) := by
    intro j hj y hy hyn
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
    refine norm_le_of_multiples _ j hj fun i _ hij => ?_
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    have hmul : (i : ℝ) * (η2 / j) ≤ η2 := by
      calc (i : ℝ) * (η2 / j) ≤ j * (η2 / j) := mul_le_mul_of_nonneg_right hij' (by positivity)
        _ = η2 := by field_simp
    rw [← map_nsmul]
    refine hψsmall _ ?_ fun n => ?_
    · rw [nsmul_eq_mul, abs_mul, Nat.abs_cast]
      exact (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)).trans hmul
    · have e : (((i • y) * s n : ℝ) : T) = i • ((y * s n : ℝ) : T) := by
        rw [← AddCircle.coe_nsmul, smul_mul_assoc]
      rw [e]
      refine norm_nsmul_le.trans ?_
      exact (mul_le_mul_of_nonneg_left (hyn n) (Nat.cast_nonneg _)).trans hmul
  -- `ψ` vanishes where `y s n → 0`
  have vanish : ∀ y : ℝ, Tendsto (fun n => ((y * s n : ℝ) : T)) atTop (𝓝 0) → ψ y = 0 := by
    intro y hy
    apply eq_zero_of_norm_small
    intro j hj
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
    set ε := η2 / j with hε
    have hεpos : 0 < ε := by positivity
    have h1 : ∀ᶠ n in atTop, ‖((y * s n : ℝ) : T)‖ < ε := by
      have := hy.norm
      rw [norm_zero] at this
      exact this.eventually_lt_const hεpos
    obtain ⟨K1, hK1⟩ := eventually_atTop.1 h1
    set p : ℤ := round (y * s K1) with hpdef
    set z : ℝ := y - p / s K1 with hz
    have hnorm : ‖((y * s K1 : ℝ) : T)‖ = |y * s K1 - p| := by
      rw [AddCircle.norm_eq, hpdef]
      norm_num
    have hd : |y * s K1 - p| < ε := hnorm ▸ hK1 K1 le_rfl
    have hs1 : (1 : ℝ) ≤ s K1 := by exact_mod_cast s_pos h0 hs h8 K1
    have hzK : z * s K1 = y * s K1 - p := by
      have := (hp K1).ne'
      rw [hz]; field_simp
    have hzabs : |z| ≤ ε := by
      have h2 : |z| * s K1 < ε := by
        have h := hd
        rwa [← hzK, abs_mul, abs_of_pos (hp K1)] at h
      have := mul_le_mul_of_nonneg_left hs1 (abs_nonneg z)
      linarith
    have hzn : ∀ n, ‖((z * s n : ℝ) : T)‖ ≤ ε := by
      intro n
      by_cases hn : n ≤ K1
      · have hmono : (s n : ℝ) ≤ s K1 := by
          exact_mod_cast Nat.le_of_dvd (s_pos h0 hs h8 K1) (s_dvd hs hn)
        refine (norm_coe_le _).trans ?_
        rw [abs_mul, abs_of_pos (hp n)]
        have h2 : |z| * s n ≤ |z| * s K1 := mul_le_mul_of_nonneg_left hmono (abs_nonneg _)
        have h3 : |z| * s K1 = |y * s K1 - p| := by
          rw [← hzK, abs_mul, abs_of_pos (hp K1)]
        linarith
      · have hn' : K1 ≤ n := (not_le.1 hn).le
        obtain ⟨q, hq⟩ := s_dvd hs hn'
        have e : ((z * s n : ℝ) : T) = ((y * s n : ℝ) : T) := by
          have e1 : z * s n = y * s n - ((p * q : ℤ) : ℝ) := by
            have := (hp K1).ne'
            rw [hz, hq]
            push_cast
            field_simp
          rw [e1, AddCircle.coe_sub, coe_int, sub_zero]
        rw [e]
        exact (hK1 n hn').le
    have h4 := hψmul j hj z hzabs hzn
    have e : ψ y = ψ z := by
      have : y = z + p / s K1 := by rw [hz]; ring
      conv_lhs => rw [this]
      rw [map_add, hψD, add_zero]
    rw [e]
    exact h4
  -- solving `y s n ≡ θ n` in the limit
  obtain ⟨k2, hk2⟩ := hrR (2 / η2)
  set sol : (ℕ → ℝ) → ℝ := fun θ =>
    ∑' k, ((if k2 ≤ k then round (θ k * r k) else 0 : ℤ) : ℝ) / s (k + 1) with hsol
  have hcoef : ∀ (θ : ℕ → ℝ) (C : ℝ), (∀ n, |θ n| ≤ C) → ∀ k,
      |((if k2 ≤ k then round (θ k * r k) else 0 : ℤ) : ℝ)|
        ≤ (C + 1 / 16) * r k := by
    intro θ C hC k
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    have h8' : (8 : ℝ) ≤ r k := by exact_mod_cast h8 k
    split_ifs
    · have h1 := abs_sub_round (θ k * r k)
      have h2 : |(round (θ k * r k) : ℝ)| ≤ |θ k * r k| + 1 / 2 := by
        have := abs_sub_abs_le_abs_sub (round (θ k * r k) : ℝ) (θ k * r k)
        rw [abs_sub_comm] at this
        linarith
      rw [abs_mul, Nat.abs_cast] at h2
      have h3 := mul_le_mul_of_nonneg_right (hC k) (hrp k).le
      linarith
    · simp only [Int.cast_zero, abs_zero]
      exact mul_nonneg (by linarith) (hrp k).le
  have hsolves : ∀ θ, Bdd θ →
      Tendsto (fun n => ((sol θ * s n - θ n : ℝ) : T)) atTop (𝓝 0) := by
    intro θ ⟨C, hC⟩
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    set D := C + 1 / 16 with hD
    have hD0 : 0 ≤ D := by linarith
    obtain ⟨-, -, hyn⟩ := tail h0 hs h8 _ D hD0 (hcoef θ C hC)
    have hbound : ∀ n, k2 ≤ n →
        ‖((sol θ * s n - θ n : ℝ) : T)‖ ≤ (1 / 2 + D * (8 / 7)) / r n := by
      intro n hn
      obtain ⟨z, hz⟩ := hyn n
      simp only [if_pos hn] at hz
      refine (norm_coe_sub_int _ z).trans ?_
      have h1 : |(round (θ n * r n) : ℝ) / r n - θ n| ≤ (1 / 2) / r n := by
        have e : (round (θ n * r n) : ℝ) / r n - θ n
            = ((round (θ n * r n) : ℝ) - θ n * r n) / r n := by
          have := (hrp n).ne'
          field_simp
        rw [e, abs_div, abs_of_pos (hrp n)]
        refine div_le_div_of_nonneg_right ?_ (hrp n).le
        rw [abs_sub_comm]
        exact abs_sub_round _
      have e : sol θ * s n - θ n - z
          = (sol θ * s n - z - (round (θ n * r n) : ℝ) / r n)
            + ((round (θ n * r n) : ℝ) / r n - θ n) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add hz h1).trans (le_of_eq ?_))
      ring
    refine squeeze_zero_norm' (a := fun n => (1 / 2 + D * (8 / 7)) / r n)
      (eventually_atTop.2 ⟨k2, hbound⟩) ?_
    exact Tendsto.div_atTop tendsto_const_nhds (tendsto_natCast_atTop_atTop.comp hr)
  have hsolsmall : ∀ θ : ℕ → ℝ, (∀ n, |θ n| ≤ η2 / 4) →
      |sol θ| ≤ η2 ∧ ∀ n, ‖((sol θ * s n : ℝ) : T)‖ ≤ η2 := by
    intro θ hθ
    have hc : ∀ k, |((if k2 ≤ k then round (θ k * r k) else 0 : ℤ) : ℝ)| ≤ (η2 / 2) * r k := by
      intro k
      split_ifs with hk
      · have h1 : |(round (θ k * r k) : ℝ)| ≤ |θ k * r k| + 1 / 2 := by
          have h := abs_sub_round (θ k * r k)
          have := abs_sub_abs_le_abs_sub (round (θ k * r k) : ℝ) (θ k * r k)
          rw [abs_sub_comm] at this
          linarith
        rw [abs_mul, Nat.abs_cast] at h1
        have h2 := mul_le_mul_of_nonneg_right (hθ k) (hrp k).le
        have h3 := hk2 k hk
        rw [div_le_iff₀ hη2pos] at h3
        linarith
      · simp only [Int.cast_zero, abs_zero]
        exact mul_nonneg (by positivity) (hrp k).le
    obtain ⟨-, hy, hyn⟩ := tail h0 hs h8 _ (η2 / 2) (by positivity) hc
    refine ⟨hy.trans (by linarith), fun n => ?_⟩
    obtain ⟨z, hz⟩ := hyn n
    refine (norm_coe_sub_int _ z).trans ?_
    have h1 : |((if k2 ≤ n then round (θ n * r n) else 0 : ℤ) : ℝ) / r n| ≤ η2 / 2 := by
      rw [abs_div, abs_of_pos (hrp n), div_le_iff₀ (hrp n)]
      exact hc n
    have h2 : (η2 / 2) * (8 / 7) / r n ≤ η2 / 14 := by
      have h8' : (8 : ℝ) ≤ r n := by exact_mod_cast h8 n
      rw [div_le_iff₀ (hrp n)]
      have := mul_le_mul_of_nonneg_left h8' hη2pos.le
      linarith
    have h3 := abs_add_le (sol θ * s n - z
        - ((if k2 ≤ n then round (θ n * r n) else 0 : ℤ) : ℝ) / r n)
      (((if k2 ≤ n then round (θ n * r n) else 0 : ℤ) : ℝ) / r n)
    rw [sub_add_cancel] at h3
    linarith
  set Ψ : (ℕ → ℝ) → T := fun θ => ψ (sol θ) with hΨ
  have hwd : ∀ θ, Bdd θ → ∀ y : ℝ,
      Tendsto (fun n => ((y * s n - θ n : ℝ) : T)) atTop (𝓝 0) → Ψ θ = ψ y := by
    intro θ hθ y hy
    have h1 := (hsolves θ hθ).sub hy
    rw [sub_zero] at h1
    have h2 : ψ (sol θ - y) = 0 := by
      refine vanish _ (h1.congr fun n => ?_)
      rw [← AddCircle.coe_sub]
      congr 1
      ring
    rw [map_sub, sub_eq_zero] at h2
    exact h2
  have Ψadd : ∀ θ θ', Bdd θ → Bdd θ' → Ψ (fun n => θ n + θ' n) = Ψ θ + Ψ θ' := by
    intro θ θ' hθ hθ'
    have h1 := (hsolves θ hθ).add (hsolves θ' hθ')
    rw [add_zero] at h1
    rw [hwd _ (hθ.add hθ') (sol θ + sol θ'), map_add]
    refine h1.congr fun n => ?_
    rw [← AddCircle.coe_add]
    congr 1
    ring
  have Ψint : ∀ q : ℕ → ℤ, Bdd (fun n => (q n : ℝ)) → Ψ (fun n => (q n : ℝ)) = 0 := by
    intro q hq
    rw [hwd _ hq 0, map_zero]
    refine tendsto_const_nhds.congr fun n => ?_
    rw [zero_mul, zero_sub, AddCircle.coe_neg, coe_int, neg_zero]
  have Ψnull : ∀ θ, Bdd θ → Tendsto θ atTop (𝓝 0) → Ψ θ = 0 := by
    intro θ hθ h
    rw [hwd θ hθ 0, map_zero]
    have h1 : Tendsto (fun n => ((-θ n : ℝ) : T)) atTop (𝓝 (((-0 : ℝ)) : T)) :=
      ((AddCircle.continuous_mk' (1 : ℝ)).tendsto _).comp h.neg
    rw [neg_zero, AddCircle.coe_zero] at h1
    refine h1.congr fun n => ?_
    rw [zero_mul, zero_sub]
  have Ψsmall : ∀ θ : ℕ → ℝ, (∀ n, |θ n| ≤ η2 / 4) → ‖Ψ θ‖ ≤ 1 / 4 := by
    intro θ hθ
    obtain ⟨h1, h2⟩ := hsolsmall θ hθ
    exact hψsmall _ h1 h2
  obtain ⟨J, W, σ, hσ, hco, hrepΨ⟩ :=
    sequence_characters Ψ (η2 / 4) (by positivity) Ψadd Ψint Ψnull Ψsmall N hN hNρ
  refine ⟨t₀, m, K, J, W, σ, ht₀le, ?_, ?_, hco, fun y => ?_⟩
  · refine (hmsum K).trans ?_
    exact_mod_cast Nat.le_add_right _ _
  · refine hσ.trans ?_
    exact_mod_cast Nat.le_add_left _ _
  set θ : ℕ → ℝ := fun n => y * s n - round (y * s n) with hθ
  have hθB : Bdd θ := ⟨1 / 2, fun n => abs_sub_round _⟩
  have hcoeθ : ∀ n, ((y * s n : ℝ) : T) = ((θ n : ℝ) : T) := by
    intro n
    rw [hθ]
    simp only
    rw [AddCircle.coe_sub, coe_int, sub_zero]
  have h1 : Ψ θ = ψ y := by
    refine hwd θ hθB y ?_
    refine tendsto_const_nhds.congr fun n => ?_
    rw [AddCircle.coe_sub, hcoeθ, sub_self]
  have h2 : ∀ j, limUnder (W j : Filter ℕ) (fun n => ((y * s n : ℝ) : T))
      = ((ulim (W j) θ : ℝ) : T) := by
    intro j
    apply Tendsto.limUnder_eq
    have h3 : Tendsto θ (W j : Filter ℕ) (𝓝 (ulim (W j) θ)) :=
      tendsto_ulim (W j) (C := 1 / 2) fun n => abs_sub_round _
    have h4 := ((AddCircle.continuous_mk' (1 : ℝ)).tendsto _).comp h3
    exact h4.congr fun n => (hcoeθ n).symm
  have e : (∑ j, σ j • limUnder (W j : Filter ℕ) (fun n => ((y * s n : ℝ) : T)))
      = ∑ j, σ j • ((ulim (W j) θ : ℝ) : T) :=
    Finset.sum_congr rfl fun j _ => by rw [h2 j]
  rw [e, ← hrepΨ θ hθB, h1, hψv]
  rw [← ht]
  abel

/-! ## The compactness argument -/

/-- `Q k`: the additive maps that are small on `V k`. -/
def Q (V : ℕ → Set ℝ) (k : ℕ) : Set (ℝ → T) :=
  {g | (∀ x y, g (x + y) = g x + g y) ∧ ∀ y ∈ V k, ‖g y‖ ≤ 1 / 4}

lemma isCompact_Q (V : ℕ → Set ℝ) (k : ℕ) : IsCompact (Q V k) := by
  refine IsClosed.isCompact ?_
  have e : Q V k = (⋂ x, ⋂ y, {g : ℝ → T | g (x + y) = g x + g y})
      ∩ ⋂ y ∈ V k, {g : ℝ → T | ‖g y‖ ≤ 1 / 4} := by
    ext g
    simp [Q]
  rw [e]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply _) ((continuous_apply x).add (continuous_apply y))
  · exact isClosed_biInter fun y _ => isClosed_le (continuous_apply y).norm continuous_const

lemma finite_separation (P : Set (ℝ → T)) (hP : IsCompact P) (S : Set ℝ)
    (h : ∀ g ∈ P, ∃ y ∈ S, 1 / 4 < ‖g y‖) :
    ∃ F : Finset ℝ, (↑F ⊆ S) ∧ ∀ g ∈ P, ∃ y ∈ F, 1 / 4 < ‖g y‖ := by
  classical
  have hU : ∀ y : S, IsOpen {g : ℝ → T | 1 / 4 < ‖g y‖} := fun y =>
    isOpen_lt continuous_const (continuous_apply (y : ℝ)).norm
  obtain ⟨F, hF⟩ := hP.elim_finite_subcover (fun y : S => {g : ℝ → T | 1 / 4 < ‖g y‖}) hU
    (fun g hg => by
      obtain ⟨y, hy, h'⟩ := h g hg
      exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, h'⟩)
  refine ⟨F.image Subtype.val, ?_, fun g hg => ?_⟩
  · intro y hy
    rw [Finset.coe_image] at hy
    obtain ⟨z, -, rfl⟩ := hy
    exact z.2
  · have := hF hg
    rw [Set.mem_iUnion₂] at this
    obtain ⟨y, hy, h'⟩ := this
    exact ⟨y, Finset.mem_image_of_mem _ hy, h'⟩

lemma nonzero_large (g : ℝ → T) (hg : ∀ x y, g (x + y) = g x + g y) (h : g ≠ 0) :
    ∃ y, 1 / 4 < ‖g y‖ := by
  by_contra hc
  push Not at hc
  apply h
  funext y
  refine eq_zero_of_norm_small _ fun N hN => norm_le_of_multiples _ N hN fun j _ _ => ?_
  have e : j • g y = g (j • y) :=
    (map_nsmul (AddMonoidHom.mk' g hg) j y).symm
  rw [e]
  exact hc _

/-- If `W` is relatively open in every `Q k` and contains `0`, then there are finite sets, from the
`(k+1)`-st on contained in `V k`, whose polar meets `⋃ Q k` inside `W`. -/
theorem polar_sequence (V : ℕ → Set ℝ) (hV : Antitone V) (W : Set (ℝ → T)) (h0 : (0 : ℝ → T) ∈ W)
    (hW : ∀ k, ∃ O : Set (ℝ → T), IsOpen O ∧ W ∩ Q V k = O ∩ Q V k) :
    ∃ Z : ℕ → Finset ℝ, (∀ k, ↑(Z (k + 1)) ⊆ V k) ∧
      ∀ k, ∀ g ∈ Q V k, (∀ j, ∀ y ∈ Z j, ‖g y‖ ≤ 1 / 4) → g ∈ W := by
  classical
  choose O hO hWO using hW
  have mem_O : ∀ k g, g ∈ Q V k → (g ∈ W ↔ g ∈ O k) := by
    intro k g hg
    have := Set.ext_iff.1 (hWO k) g
    simpa [hg] using this
  have mono : ∀ k, Q V k ⊆ Q V (k + 1) := fun k g hg =>
    ⟨hg.1, fun y hy => hg.2 y (hV (Nat.le_succ k) hy)⟩
  have zero_mem : (0 : ℝ → T) ∈ Q V 0 := ⟨fun _ _ => by simp, fun _ _ => by simp⟩
  let Good : ℕ → Finset ℝ → Prop := fun k Y =>
    ∀ g ∈ Q V k, (∀ y ∈ Y, ‖g y‖ ≤ 1 / 4) → g ∈ W
  have base : ∃ Y : Finset ℝ, Good 0 Y := by
    have hP : IsCompact (Q V 0 \ O 0) := (isCompact_Q V 0).diff (hO 0)
    obtain ⟨F, -, hF⟩ := finite_separation _ hP Set.univ (fun g hg => by
      have h1 : g ≠ 0 := by
        intro h
        exact hg.2 (h ▸ (mem_O 0 0 zero_mem).1 h0)
      obtain ⟨y, hy⟩ := nonzero_large g hg.1.1 h1
      exact ⟨y, trivial, hy⟩)
    refine ⟨F, fun g hg hsmall => ?_⟩
    rw [mem_O 0 g hg]
    by_contra hgO
    obtain ⟨y, hy, hlt⟩ := hF g ⟨hg, hgO⟩
    exact absurd (hsmall y hy) (not_le.2 hlt)
  have step : ∀ k Y, Good k Y → ∃ F : Finset ℝ, ↑F ⊆ V k ∧ Good (k + 1) (Y ∪ F) := by
    intro k Y hY
    have hP : IsCompact ((Q V (k + 1) ∩ ⋂ y ∈ Y, {g : ℝ → T | ‖g y‖ ≤ 1 / 4}) \ O (k + 1)) :=
      ((isCompact_Q V (k + 1)).inter_right (isClosed_biInter fun y _ =>
        isClosed_le (continuous_apply y).norm continuous_const)).diff (hO (k + 1))
    obtain ⟨F, hFV, hF⟩ := finite_separation _ hP (V k) (fun g hg => by
      obtain ⟨⟨hgQ, hgY⟩, hgO⟩ := hg
      rw [Set.mem_iInter₂] at hgY
      by_contra hc
      push Not at hc
      have hgk : g ∈ Q V k := ⟨hgQ.1, hc⟩
      exact hgO ((mem_O (k + 1) g hgQ).1 (hY g hgk hgY)))
    refine ⟨F, hFV, fun g hg hsmall => ?_⟩
    rw [mem_O (k + 1) g hg]
    by_contra hgO
    obtain ⟨y, hy, hlt⟩ := hF g ⟨⟨hg, Set.mem_iInter₂.2 fun y hy =>
      hsmall y (Finset.mem_union_left _ hy)⟩, hgO⟩
    exact absurd (hsmall y (Finset.mem_union_right _ hy)) (not_le.2 hlt)
  choose F hFV hFG using step
  obtain ⟨Y0, hY0⟩ := base
  let Y : (k : ℕ) → {Y : Finset ℝ // Good k Y} := fun k =>
    Nat.rec (motive := fun k => {Y : Finset ℝ // Good k Y}) ⟨Y0, hY0⟩
      (fun k Yk => ⟨Yk.1 ∪ F k Yk.1 Yk.2, hFG k Yk.1 Yk.2⟩) k
  let Z : ℕ → Finset ℝ := fun k =>
    Nat.casesOn k Y0 (fun j => F j (Y j).1 (Y j).2)
  have hYZ : ∀ k, ∀ y ∈ (Y k).1, ∃ j, y ∈ Z j := by
    intro k
    induction k with
    | zero => exact fun y hy => ⟨0, hy⟩
    | succ k ih =>
      intro y hy
      rcases Finset.mem_union.1 hy with h | h
      · exact ih y h
      · exact ⟨k + 1, h⟩
  refine ⟨Z, fun k => hFV k _ _, fun k g hg hsmall => ?_⟩
  refine (Y k).2 g hg fun y hy => ?_
  obtain ⟨j, hj⟩ := hYZ k y hy
  exact hsmall j y hj

end Reflexive
end PVGFour
