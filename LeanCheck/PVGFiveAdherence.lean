import Mathlib
import LeanCheck.PVGFiveVicinity

/-!
# The adherence of the lacunary PVG and of the lacunary group is not idempotent (Lean check)

For an ideal `I` the adherence of a set `X` for the convergence "Bohr convergent and with a member in
`I`" is `adh I X`, the union of the Bohr closures of the sets `J ∩ X` with `J ∈ I`. With the set
`Cvic` of `PVGFiveVicinity`, `0` is not in `adh I Cvic` but is in `adh I (adh I Cvic)`, for every
ideal `I ⊆ IS` that has the sets used; in particular for `IS` and for the integer ideal `IZ`.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

open Filter Topology Set Pointwise
open scoped Classical

namespace PVG
namespace Lac
open Q95

/-- The adherence of `X` for the ideal `I`. -/
def adh (I : Set (Set ℝ)) (X : Set ℝ) : Set ℝ := ⋃ J ∈ I, @closure ℝ bohrTop (J ∩ X)

/-- No piece has `0` in the Bohr closure of its intersection with `Cvic`. -/
lemma zero_notMem_adh_Cvic (I : Set (Set ℝ)) (hsub : ∀ J ∈ I, J ∈ IS) :
    (0 : ℝ) ∉ adh I Cvic := by
  classical
  let tB : TopologicalSpace ℝ := bohrTop
  intro h
  obtain ⟨J, hJ, h⟩ := mem_iUnion₂.1 h
  obtain ⟨m0, l, hJsub⟩ := hsub J hJ
  obtain ⟨i0, hi0⟩ := pos_not_mem_piece m0 l
  have hs : J ∩ Cvic ⊆ ⋃ p : Fin i0, ⋃ q : Fin p.1, {y | 1 ≤ q.1 ∧ y ∈ Cpq p.1 q.1} := by
    rintro y ⟨hyJ, p, q, hq, hqp, n, m, hn, hnm, rfl⟩
    have hMM : MM p = 3 * p + 4 := rfl
    have hlt : p < i0 := by
      by_contra hge
      exact hi0 p (not_lt.1 hge) p q n m (by omega) (by omega) hnm (by omega) hn (hJsub hyJ)
    exact mem_iUnion.2 ⟨⟨p, hlt⟩, mem_iUnion.2 ⟨⟨q, hqp⟩, hq, n, m, hn, hnm, rfl⟩⟩
  have h3 := closure_mono hs h
  rw [closure_iUnion_of_finite] at h3
  obtain ⟨p, hp⟩ := mem_iUnion.1 h3
  rw [closure_iUnion_of_finite] at hp
  obtain ⟨q, hq⟩ := mem_iUnion.1 hp
  by_cases hq1 : 1 ≤ q.1
  · refine zero_notMem_closure_Cpq hq1 q.2 (closure_mono ?_ hq)
    exact fun y hy => hy.2
  · have h4 : {y : ℝ | 1 ≤ q.1 ∧ y ∈ Cpq p.1 q.1} = ∅ := by
      ext y
      simp [hq1]
    rw [h4, closure_empty] at hq
    exact hq

/-- Every `s p - s q` with `1 ≤ q < p` is adherent to `Cvic` through one translated piece. -/
lemma sub_mem_adh_Cvic (I : Set (Set ℝ))
    (h2 : ∀ i a b : ℕ, 1 ≤ a → 1 ≤ b → (fun w => (sS a - sS b) + w) '' Jc (cc i) ∈ I)
    {p q : ℕ} (hq : 1 ≤ q) (hqp : q < p) : sS p - sS q ∈ adh I Cvic := by
  classical
  let tB : TopologicalSpace ℝ := bohrTop
  have hp1 : 1 ≤ p := by omega
  set u : ℝ := sS p - sS q with hu
  refine mem_iUnion₂.2 ⟨_, h2 p p q hp1 hq, mem_closure_iff_nhds.2 fun N hN => ?_⟩
  rw [nhds_bohr] at hN
  obtain ⟨Y, hY, hYN⟩ := Filter.mem_comap.1 hN
  have hY' : (fun z : K => e u + z) ⁻¹' Y ∈ 𝓝 (0 : K) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hY)
  obtain ⟨n, m, hn, hnm, hnmY⟩ := close_pair (fun k => cc p • e (sS k)) hY' (MM p)
  set w : ℝ := cc p * (sS n - sS m) with hw
  have hMM : MM p = 3 * p + 4 := rfl
  have hwJ : w ∈ Jc (cc p) := ⟨n, m, by omega, by omega, rfl⟩
  have hy : e (u + w) ∈ Y := by
    have h3 : e (u + w) = e u + (cc p • e (sS n) - cc p • e (sS m)) := by
      rw [e_add, hw, e_mul_sub]
    rw [h3]
    exact hnmY
  exact ⟨u + w, hYN hy, ⟨w, hwJ, rfl⟩, p, q, hq, hqp, n, m, hn, hnm, rfl⟩

/-- The adherence is not idempotent: `0` is not adherent to `Cvic` but is adherent to its
adherence. -/
theorem adherence_not_idempotent (I : Set (Set ℝ)) (hsub : ∀ J ∈ I, J ∈ IS) (h1 : Jc 1 ∈ I)
    (h2 : ∀ i a b : ℕ, 1 ≤ a → 1 ≤ b → (fun w => (sS a - sS b) + w) '' Jc (cc i) ∈ I) :
    (0 : ℝ) ∉ adh I Cvic ∧ (0 : ℝ) ∈ adh I (adh I Cvic) := by
  classical
  let tB : TopologicalSpace ℝ := bohrTop
  refine ⟨zero_notMem_adh_Cvic I hsub, mem_iUnion₂.2 ⟨_, h1, mem_closure_iff_nhds.2 fun N hN => ?_⟩⟩
  rw [nhds_bohr, e_zero] at hN
  obtain ⟨Y, hY, hYN⟩ := Filter.mem_comap.1 hN
  have hneg : (fun z : K => -z) ⁻¹' Y ∈ 𝓝 (0 : K) :=
    continuous_neg.continuousAt.preimage_mem_nhds (by rwa [neg_zero])
  obtain ⟨q, p, hq, hqp, hpq⟩ := close_pair (fun k => e (sS k)) hneg 1
  set u : ℝ := sS p - sS q with hu
  have hpq' : e u ∈ Y := by
    have h3 : e u = -(e (sS q) - e (sS p)) := by rw [hu, e_sub, neg_sub]
    rw [h3]
    exact hpq
  have huJ : u ∈ Jc 1 := ⟨p, q, by omega, hq, by rw [one_mul]⟩
  exact ⟨u, hYN hpq', huJ, sub_mem_adh_Cvic I h2 hq hqp⟩

/-- The lacunary PVG. -/
theorem adherence_not_idempotent_IS :
    (0 : ℝ) ∉ adh IS Cvic ∧ (0 : ℝ) ∈ adh IS (adh IS Cvic) :=
  adherence_not_idempotent IS (fun _ h => h) (Jc_mem_IS 1) fun i a b ha hb =>
    ⟨0, [1, -1, cc i, -cc i], translate_Jc_subset (cc i) a b ha hb⟩

/-- The lacunary group with integer coefficients. -/
theorem adherence_not_idempotent_IZ :
    (0 : ℝ) ∉ adh IZ Cvic ∧ (0 : ℝ) ∈ adh IZ (adh IZ Cvic) := by
  refine adherence_not_idempotent IZ IZ_sub_IS ?_ fun i a b ha hb => ?_
  · refine ⟨0, [1, -1], ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨1, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
    · rintro z ⟨a, b, ha, hb, rfl⟩
      refine ⟨0, ⟨by simp, by simp⟩, 1 * sS a + ((-1) * sS b + 0), ?_, by ring⟩
      refine ⟨1 * sS a, ⟨sS a, Sset_mem_pos ha, rfl⟩, (-1) * sS b + 0, ?_, rfl⟩
      exact ⟨(-1) * sS b, ⟨sS b, Sset_mem_pos hb, rfl⟩, 0, rfl, rfl⟩
  · have hcc : ∃ k : ℤ, cc i = k := ⟨3 ^ i, by unfold cc; push_cast; ring⟩
    refine ⟨0, [1, -1, cc i, -cc i], ?_, translate_Jc_subset (cc i) a b ha hb⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact hcc
    · obtain ⟨k, hk⟩ := hcc
      exact ⟨-k, by rw [hk]; push_cast; ring⟩

end Lac
end PVG
