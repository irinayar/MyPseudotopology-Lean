import Mathlib
import LeanCheck.PVGFiveSparse

/-!
# Which dilates lie in the sparse ideals, and their cofinality (Lean check)

`s`, `S`, `Is` as in `PVGFiveSparse`.

* `finite_dil` : if `a` is not a signed subset sum of `b₁, …, b_k`, then only finitely many `a s n`
  lie in `[-h, h] + b₁ S + … + b_k S`.
* `dil_mem_iff` : for an additive subgroup `A` of coefficients, `a S` belongs to the ideal with
  coefficients in `A` exactly when `a ∈ A`.
* `not_cofinal` : no family of fewer than continuum many members of `Is` is cofinal in `Is`
  (`not_countably_generated` for countable families).

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

open Filter Topology Set Pointwise Cardinal
open scoped Classical

namespace PVGFive
namespace Sparse

open PVG PVG.Q95 PVG.Lac

variable {s : ℕ → ℝ}

/-- Only finitely many `a s n` lie in a piece whose signed coefficient sums miss `a`. -/
theorem finite_dil (hs : Fast s) (h : ℝ) (l : List ℝ) {a : ℝ} (ha : a ∉ Cset l) :
    {n : ℕ | a * s n ∈ Icc (-h) h + sumS s l}.Finite := by
  obtain ⟨δ, hδ, hmin⟩ := exists_delta (Cset l ∪ (Cset l).image (fun c => a - c))
  set b : ℝ := (l.map abs).sum with hb
  have hb0 : 0 ≤ b := List.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact abs_nonneg y
  have hs0 := hs.pos 0
  have hq : 0 ≤ |h| / s 0 := div_nonneg (abs_nonneg h) hs0.le
  set M : ℝ := (|a| + b + |h| / s 0 + 1) / δ with hM
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.ratio.eventually_ge_atTop M)
  refine (Set.finite_Iic N).subset fun n hn => ?_
  by_contra hnN
  rw [Set.mem_Iic, not_le] at hnN
  obtain ⟨x0, hx0, σ, hσ, hsum⟩ := hn
  have hx0' : |x0| ≤ |h| := (abs_le.2 ⟨hx0.1, hx0.2⟩).trans (le_abs_self h)
  obtain ⟨d, hd, hnorm, hlc⟩ := rep l σ hσ
  set f : ℕ →₀ ℝ := Finsupp.single n a - d with hf
  have hfx : Finsupp.linearCombination ℝ s f = x0 := by
    have hsum' : x0 + σ = a * s n := hsum
    rw [hf, map_sub, Finsupp.linearCombination_single, hlc, smul_eq_mul]
    linarith
  have hfn : ∀ T : Finset ℕ, ∑ k ∈ T, |f k| ≤ |a| + b := by
    intro T
    have h1 : ∑ k ∈ T, |f k| ≤ ∑ k ∈ T, (|(Finsupp.single n a : ℕ →₀ ℝ) k| + |d k|) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [hf, Finsupp.sub_apply]
      exact abs_sub _ _
    rw [Finset.sum_add_distrib] at h1
    linarith [sum_abs_single T n a, hnorm T]
  have hfm : f n = a - d n := by
    rw [hf, Finsupp.sub_apply, Finsupp.single_eq_same]
  have hfm0 : f n ≠ 0 := by
    rw [hfm]
    intro h0
    exact ha (by rw [sub_eq_zero.1 h0]; exact hd n)
  have hne : f.support.Nonempty := ⟨n, Finsupp.mem_support_iff.2 hfm0⟩
  set T : ℕ := f.support.max' hne with hT
  have hTmem : T ∈ f.support := f.support.max'_mem hne
  have hnT : n ≤ T := f.support.le_max' n (Finsupp.mem_support_iff.2 hfm0)
  have hfT : δ ≤ |f T| := by
    have hT0 : f T ≠ 0 := Finsupp.mem_support_iff.1 hTmem
    rcases eq_or_lt_of_le hnT with h4 | h4
    · refine hmin _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨d n, hd n, ?_⟩)) hT0
      rw [← h4, hfm]
    · have h5 : f T = -d T := by
        rw [hf, Finsupp.sub_apply, Finsupp.single_eq_of_ne' h4.ne, zero_sub]
      have h6 : d T ≠ 0 := fun h7 => hT0 (by rw [h5, h7, neg_zero])
      rw [h5, abs_neg]
      exact hmin _ (Finset.mem_union_left _ (hd T)) h6
  have hTm1 : T - 1 + 1 = T := by omega
  have hbig : M * s (T - 1) ≤ s T := by
    have h4 := hN (T - 1) (by omega)
    rw [hTm1] at h4
    exact (le_div_iff₀ (hs.pos _)).1 h4
  have hsplit : x0 = f T * s T + ∑ k ∈ f.support.erase T, f k * s k := by
    rw [← hfx, Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    exact (Finset.add_sum_erase _ (fun k => f k * s k) hTmem).symm
  have hrest : |∑ k ∈ f.support.erase T, f k * s k| ≤ (|a| + b) * s (T - 1) := by
    calc |∑ k ∈ f.support.erase T, f k * s k| ≤ ∑ k ∈ f.support.erase T, |f k * s k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ f.support.erase T, |f k| * s (T - 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [abs_mul, abs_of_pos (hs.pos k)]
          refine mul_le_mul_of_nonneg_left (hs.mono.monotone ?_) (abs_nonneg _)
          obtain ⟨h4, h5⟩ := Finset.mem_erase.1 hk
          have h6 : k ≤ T := f.support.le_max' k h5
          omega
      _ = (∑ k ∈ f.support.erase T, |f k|) * s (T - 1) := (Finset.sum_mul _ _ _).symm
      _ ≤ (|a| + b) * s (T - 1) := mul_le_mul_of_nonneg_right (hfn _) (hs.pos _).le
  have hfirst : δ * (M * s (T - 1)) ≤ |f T * s T| := by
    rw [abs_mul, abs_of_pos (hs.pos T)]
    have hM0 : 0 ≤ M := by
      rw [hM]
      exact div_nonneg (by positivity) hδ.le
    exact mul_le_mul hfT hbig (mul_nonneg hM0 (hs.pos _).le) (abs_nonneg _)
  have hδM : δ * M = |a| + b + |h| / s 0 + 1 := by
    rw [hM]
    field_simp
  have hlow : (|h| / s 0 + 1) * s (T - 1) ≤ |x0| := by
    have h4 : |f T * s T| ≤ |x0| + |∑ k ∈ f.support.erase T, f k * s k| := by
      have h5 : f T * s T = x0 - ∑ k ∈ f.support.erase T, f k * s k := by
        rw [hsplit]
        ring
      rw [h5]
      exact abs_sub _ _
    have h6 : δ * (M * s (T - 1)) = (|a| + b) * s (T - 1) + (|h| / s 0 + 1) * s (T - 1) := by
      rw [← mul_assoc, hδM]
      ring
    linarith
  have h7 : (|h| / s 0 + 1) * s 0 ≤ (|h| / s 0 + 1) * s (T - 1) :=
    mul_le_mul_of_nonneg_left (hs.mono.monotone (Nat.zero_le _)) (by linarith)
  have h8 : (|h| / s 0 + 1) * s 0 = |h| + s 0 := by
    field_simp
  linarith

/-- The ideal with coefficients in a set `A`. -/
def IsA (s : ℕ → ℝ) (A : Set ℝ) : Set (Set ℝ) :=
  {J | ∃ (h : ℝ) (l : List ℝ), (∀ a ∈ l, a ∈ A) ∧ J ⊆ Icc (-h) h + sumS s l}

lemma Cset_subset (A : AddSubgroup ℝ) : ∀ l : List ℝ, (∀ a ∈ l, a ∈ A) → ∀ c ∈ Cset l, c ∈ A
  | [], _, c, hc => by
    have h0 : c = 0 := by simpa [Cset] using hc
    rw [h0]
    exact A.zero_mem
  | a :: l, hl, c, hc => by
    have ih := Cset_subset A l fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have ha := hl a List.mem_cons_self
    simp only [Cset, Finset.mem_union, Finset.mem_image] at hc
    rcases hc with (hc | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩
    · exact ih c hc
    · exact A.add_mem (ih d hd) ha
    · exact A.sub_mem (ih d hd) ha

/-- `a S` belongs to the ideal with coefficients in the subgroup `A` exactly when `a ∈ A`. -/
theorem dil_mem_iff (hs : Fast s) (A : AddSubgroup ℝ) (a : ℝ) :
    (fun t => a * t) '' Sg s ∈ IsA s A ↔ a ∈ A := by
  constructor
  · rintro ⟨h, l, hl, hsub⟩
    by_contra ha
    have hC : a ∉ Cset l := fun hc => ha (Cset_subset A l hl a hc)
    have hfin := finite_dil hs h l hC
    have huniv : {n : ℕ | a * s n ∈ Icc (-h) h + sumS s l} = Set.univ :=
      Set.eq_univ_of_forall fun n => hsub ⟨s n, s_mem n, rfl⟩
    rw [huniv] at hfin
    exact Set.infinite_univ hfin
  · intro ha
    refine ⟨0, [a], by simpa using ha, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨0, ⟨by simp, by simp⟩, a • t + 0, ⟨a • t, ⟨t, ht, rfl⟩, 0, rfl, rfl⟩, by simp⟩

lemma dil_mem_Is (a : ℝ) : (fun t => a * t) '' Sg s ∈ Is s := by
  refine ⟨0, [a], ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨0, ⟨by simp, by simp⟩, a • t + 0, ⟨a • t, ⟨t, ht, rfl⟩, 0, rfl, rfl⟩, by simp⟩

lemma sUnion_mem_Is (hs : Fast s) (F : Finset (Set ℝ)) (hF : ∀ J ∈ F, J ∈ Is s) :
    ⋃₀ (F : Set (Set ℝ)) ∈ Is s := by
  induction F using Finset.induction with
  | empty =>
    simpa using (Is_isIdeal hs).empty_mem
  | insert J F _ ih =>
    rw [Finset.coe_insert, sUnion_insert]
    exact (Is_isIdeal hs).union (hF J (Finset.mem_insert_self _ _))
      (ih fun K hK => hF K (Finset.mem_insert_of_mem hK))

/-- No family of fewer than continuum many members of `Is` is cofinal in `Is`: there is `a` such
that `a S` is contained in no finite union of members of the family. -/
theorem not_cofinal (hs : Fast s) (G : Set (Set ℝ)) (hG : G ⊆ Is s) (hcard : #G < 𝔠) :
    ∃ a : ℝ, ∀ F : Finset G, ¬ (fun t => a * t) '' Sg s ⊆ ⋃ J ∈ F, (J : Set ℝ) := by
  classical
  have hpiece : ∀ F : Finset G, ∃ (h : ℝ) (l : List ℝ),
      (⋃ J ∈ F, (J : Set ℝ)) ⊆ Icc (-h) h + sumS s l := by
    intro F
    have h1 := sUnion_mem_Is hs (F.image Subtype.val) fun J hJ => by
      obtain ⟨K, -, rfl⟩ := Finset.mem_image.1 hJ
      exact hG K.2
    obtain ⟨h, l, hsub⟩ := h1
    refine ⟨h, l, subset_trans (iUnion₂_subset fun J hJ => ?_) hsub⟩
    exact subset_sUnion_of_mem (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hJ))
  choose h l hsub using hpiece
  set B : Set ℝ := ⋃ F : Finset G, (Cset (l F) : Set ℝ) with hB
  have hBlt : #B < 𝔠 := by
    have h1 : #(Finset G) ≤ max ℵ₀ #G := by
      rcases finite_or_infinite G with hf | hi
      · exact (lt_aleph0_of_finite _).le.trans (le_max_left _ _)
      · rw [mk_finset_of_infinite]
        exact le_max_right _ _
    have h2 : #(Finset G) < 𝔠 := h1.trans_lt (max_lt aleph0_lt_continuum hcard)
    have h3 : #B ≤ #(Finset G) * ℵ₀ := by
      refine (mk_iUnion_le _).trans (mul_le_mul' le_rfl (ciSup_le' fun F => ?_))
      exact (lt_aleph0_of_finite _).le
    exact h3.trans_lt (mul_lt_of_lt aleph0_le_continuum h2 aleph0_lt_continuum)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a ∉ B := by
    by_contra hno
    push Not at hno
    have h1 : B = Set.univ := Set.eq_univ_of_forall hno
    rw [h1, Cardinal.mk_univ, mk_real] at hBlt
    exact lt_irrefl _ hBlt
  refine ⟨a, fun F hF => ?_⟩
  have hC : a ∉ Cset (l F) := fun hc => ha (mem_iUnion.2 ⟨F, hc⟩)
  have hfin := finite_dil hs (h F) (l F) hC
  have huniv : {n : ℕ | a * s n ∈ Icc (-(h F)) (h F) + sumS s (l F)} = Set.univ :=
    Set.eq_univ_of_forall fun n => hsub F (hF ⟨s n, s_mem n, rfl⟩)
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

/-- `Is` is not countably generated. -/
theorem not_countably_generated (hs : Fast s) (G : Set (Set ℝ)) (hG : G ⊆ Is s)
    (hc : G.Countable) :
    ∃ J ∈ Is s, ∀ F : Finset G, ¬ J ⊆ ⋃ K ∈ F, (K : Set ℝ) := by
  have h1 : #G ≤ ℵ₀ := by
    have := hc.to_subtype
    exact mk_le_aleph0
  obtain ⟨a, ha⟩ := not_cofinal hs G hG (h1.trans_lt aleph0_lt_continuum)
  exact ⟨_, dil_mem_Is a, ha⟩

end Sparse
end PVGFive
