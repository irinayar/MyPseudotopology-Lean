import LeanCheck.PGEightNoUniformK

/-!
# PGeight, Theorem `thm:noUniformK`: the algebra of one stage

For a finite set `J` of offsets, `a : ℤ` and exponents `e : ℤ → ℕ`, the block polynomial is
`blockPoly a J e = a * ∏_{h ∈ J} (X + h)^{e h}`. In the paragraph "Patterns at one stage" of the
proof of `thm:noUniformK`, the elements of a short pattern are values at `n` of block polynomials
whose pairwise differences are nonzero constants. We prove:

* `exponent_disjoint`: two such polynomials have disjoint exponent supports in `J`;
* `card_le_of_constant_differences`: a family of nonconstant block polynomials with pairwise
  nonzero constant differences has at most `|J|` members;
* `same_lead_and_degree`: a constant difference of two nonconstant block polynomials forces the
  same coefficient `a` and the same total degree;
* `stage_congr`: hence, if all offsets are congruent modulo `M`, the two values at any `n` are
  congruent modulo `M`.
-/

namespace PG
namespace EightNoUniformK

open Polynomial

noncomputable def blockPoly (a : ℤ) (J : Finset ℤ) (e : ℤ → ℕ) : ℤ[X] :=
  C a * ∏ h ∈ J, (X + C h) ^ e h

theorem eval_blockPoly (a : ℤ) (J : Finset ℤ) (e : ℤ → ℕ) (n : ℤ) :
    (blockPoly a J e).eval n = a * ∏ h ∈ J, (n + h) ^ e h := by
  simp [blockPoly, eval_prod]

theorem blockPoly_root (a : ℤ) (J : Finset ℤ) (e : ℤ → ℕ) {h : ℤ} (hJ : h ∈ J) (he : e h ≠ 0) :
    (blockPoly a J e).eval (-h) = 0 := by
  rw [eval_blockPoly]
  rw [Finset.prod_eq_zero hJ (by simp [he])]
  simp

theorem exponent_disjoint (a b δ : ℤ) (J : Finset ℤ) (e f : ℤ → ℕ) (hδ : δ ≠ 0)
    (hd : blockPoly a J e - blockPoly b J f = C δ) : ∀ h ∈ J, e h = 0 ∨ f h = 0 := by
  intro h hJ
  by_contra hc
  simp only [not_or] at hc
  exact no_common_root _ _ δ hδ hd (-h) (blockPoly_root a J e hJ hc.1) (blockPoly_root b J f hJ hc.2)

theorem card_le_of_constant_differences {ι : Type*} (I : Finset ι) (J : Finset ℤ) (a : ι → ℤ)
    (e : ι → ℤ → ℕ) (hne : ∀ i ∈ I, ∃ h ∈ J, e i h ≠ 0)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∃ δ : ℤ, δ ≠ 0 ∧ blockPoly (a i) J (e i) - blockPoly (a j) J (e j) = C δ) :
    I.card ≤ J.card := by
  classical
  choose! g hgJ hge using hne
  refine Finset.card_le_card_of_injOn g (fun i hi => hgJ i hi) ?_
  intro i hi j hj hij
  by_contra hne'
  obtain ⟨δ, hδ, hdij⟩ := hd i hi j hj hne'
  rcases exponent_disjoint _ _ δ J _ _ hδ hdij (g i) (hgJ i hi) with h0 | h0
  · exact hge i hi h0
  · rw [hij] at h0; exact hge j hj h0

theorem natDegree_blockPoly {a : ℤ} (ha : a ≠ 0) (J : Finset ℤ) (e : ℤ → ℕ) :
    (blockPoly a J e).natDegree = ∑ h ∈ J, e h := by
  rw [blockPoly, natDegree_C_mul ha, natDegree_prod_of_monic _ _ (fun h _ => (monic_X_add_C h).pow _)]
  exact Finset.sum_congr rfl fun h _ => natDegree_pow_X_add_C (e h) h

theorem leadingCoeff_blockPoly (a : ℤ) (J : Finset ℤ) (e : ℤ → ℕ) :
    (blockPoly a J e).leadingCoeff = a := by
  rw [blockPoly, leadingCoeff_mul, leadingCoeff_C,
    (monic_prod_of_monic _ _ (fun h _ => (monic_X_add_C h).pow (e h))).leadingCoeff, mul_one]

theorem same_lead_and_degree {a b δ : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (J : Finset ℤ) (e f : ℤ → ℕ)
    (hf : 0 < ∑ h ∈ J, f h) (hd : blockPoly a J e - blockPoly b J f = C δ) :
    a = b ∧ ∑ h ∈ J, e h = ∑ h ∈ J, f h := by
  have hW : blockPoly a J e = blockPoly b J f + C δ := by rw [← hd]; ring
  have hdegV : 0 < (blockPoly b J f).degree := by
    rw [degree_eq_natDegree (by
      intro h0; have := congrArg leadingCoeff h0; rw [leadingCoeff_blockPoly] at this; simp at this
      exact hb this), natDegree_blockPoly hb]
    exact_mod_cast hf
  constructor
  · have hlc := congrArg leadingCoeff hW
    rw [leadingCoeff_blockPoly, add_comm, leadingCoeff_add_of_degree_lt
      (lt_of_le_of_lt degree_C_le hdegV), leadingCoeff_blockPoly] at hlc
    exact hlc
  · have hdeg := congrArg natDegree hW
    rw [natDegree_add_C, natDegree_blockPoly ha, natDegree_blockPoly hb] at hdeg
    exact hdeg

theorem stage_congr {a b δ : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (J : Finset ℤ) (e f : ℤ → ℕ)
    (hf : 0 < ∑ h ∈ J, f h) (hd : blockPoly a J e - blockPoly b J f = C δ)
    (M : ℕ) (h₀ : ℤ) (hJ : ∀ h ∈ J, h ≡ h₀ [ZMOD M]) (n : ℤ) :
    (blockPoly a J e).eval n ≡ (blockPoly b J f).eval n [ZMOD M] := by
  obtain ⟨hab, hsum⟩ := same_lead_and_degree ha hb J e f hf hd
  rw [eval_blockPoly, eval_blockPoly]
  refine (block_congr M a n h₀ J e hJ).trans ?_
  rw [hab, hsum]
  exact (block_congr M b n h₀ J f hJ).symm

end EightNoUniformK
end PG
