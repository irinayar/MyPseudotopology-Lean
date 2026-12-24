import LeanCheck.ThreePrimesIdentifiabilityM103
import LeanCheck.ThreePrimesVandermondeMomentsM94
import Mathlib.Data.Finset.Sort

/-!
# ThreePrimesIdentifiabilityFinalM104: the identifiability lemma, assembled end to end
(`ThreePrimesIV.tex`, §5.9, Lemma "a sparse law is identified by its own first few moments")

Claude, Thursday 2026-12-24 (Phoenix). Combines `ThreePrimesIdentifiabilityM103.support_subset`
(support containment: `q`'s support lies in `p`'s support `S`) with
`ThreePrimesVandermondeMomentsM94.moments_determine_weights` (distinct nodes, matching moments,
forces equal weights) to conclude the lemma's full statement: `q = p` on all of `range d`, not
just the containment of supports. This is the "final half-step" flagged as a possible later pass
when M103 landed.

No `sorry`, no new axiom.
-/

namespace ThreePrimesIdentifiabilityFinalM104

open Finset ThreePrimesIdentifiabilityM103 ThreePrimesVandermondeMomentsM94

/-- The full identifiability lemma: a real-valued candidate law `q` matching a sparse real law
`p`'s first `k+1` moments must equal `p` everywhere on `range d`. -/
theorem eq_of_matching_moments {d k : ℕ} (hk : k < d) {z : ℂ} (hz : IsPrimitiveRoot z d)
    {S : Finset ℕ} (hS : S ⊆ range d) (hSk : S.card = k) {p q : ℕ → ℂ}
    (hpr : ∀ x ∈ range d, (starRingEnd ℂ) (p x) = p x)
    (hqr : ∀ x ∈ range d, (starRingEnd ℂ) (q x) = q x)
    (hpnn : ∀ x ∈ range d, 0 ≤ (p x).re) (hqnn : ∀ x ∈ range d, 0 ≤ (q x).re)
    (hpS : ∀ x ∈ range d, p x ≠ 0 → x ∈ S)
    (hmatch : ∀ m ≤ k, ∑ x ∈ range d, q x * z ^ (m * x) = ∑ x ∈ range d, p x * z ^ (m * x)) :
    ∀ x ∈ range d, q x = p x := by
  -- Step 1 (M103): `q`'s support lies in `S` too.
  have hqS : ∀ x ∈ range d, q x ≠ 0 → x ∈ S :=
    support_subset hk hz hS hSk hpr hqr hpnn hqnn hpS hmatch
  -- Step 2: the node vector `v : Fin k → ℂ`, via `S`'s order embedding, and its injectivity.
  set e := S.orderEmbOfFin hSk with he
  set v : Fin k → ℂ := fun i => z ^ (e i : ℕ) with hv
  have hvinj : Function.Injective v := by
    intro i i' hii'
    apply e.injective
    exact hz.pow_inj (Finset.mem_range.mp (hS (S.orderEmbOfFin_mem hSk i)))
      (Finset.mem_range.mp (hS (S.orderEmbOfFin_mem hSk i'))) hii'
  have hvpow : ∀ (i : Fin k) (m : ℕ), v i ^ m = z ^ (m * (e i : ℕ)) := by
    intro i m
    change (z ^ (e i : ℕ)) ^ m = z ^ (m * (e i : ℕ))
    rw [← pow_mul, mul_comm]
  -- Step 3: the moment-matching hypothesis, restricted to `S` and reindexed via `e`.
  have hmatch' : ∀ m : Fin k, ∑ i, (q (e i)) * (v i) ^ (m : ℕ)
      = ∑ i, (p (e i)) * (v i) ^ (m : ℕ) := by
    intro m
    have hmk : (m : ℕ) ≤ k := le_of_lt m.isLt
    have hmatch_m := hmatch m hmk
    have hq_restrict :
        ∑ x ∈ S, q x * z ^ ((m : ℕ) * x) = ∑ x ∈ range d, q x * z ^ ((m : ℕ) * x) := by
      apply Finset.sum_subset hS
      intro x hx hxS
      have hqx0 : q x = 0 := by
        by_contra hqx; exact hxS (hqS x hx hqx)
      rw [hqx0]; ring
    have hp_restrict :
        ∑ x ∈ S, p x * z ^ ((m : ℕ) * x) = ∑ x ∈ range d, p x * z ^ ((m : ℕ) * x) := by
      apply Finset.sum_subset hS
      intro x hx hxS
      have hpx0 : p x = 0 := by
        by_contra hpx; exact hxS (hpS x hx hpx)
      rw [hpx0]; ring
    rw [← hq_restrict, ← hp_restrict] at hmatch_m
    have hqreindex :
        ∑ x ∈ S, q x * z ^ ((m : ℕ) * x) = ∑ i, q (e i) * z ^ ((m : ℕ) * (e i : ℕ)) := by
      rw [← Finset.map_orderEmbOfFin_univ S hSk, Finset.sum_map]
      rfl
    have hpreindex :
        ∑ x ∈ S, p x * z ^ ((m : ℕ) * x) = ∑ i, p (e i) * z ^ ((m : ℕ) * (e i : ℕ)) := by
      rw [← Finset.map_orderEmbOfFin_univ S hSk, Finset.sum_map]
      rfl
    rw [hqreindex, hpreindex] at hmatch_m
    rw [show (∑ i, (q (e i)) * (v i) ^ (m : ℕ)) = ∑ i, q (e i) * z ^ ((m : ℕ) * (e i : ℕ)) from
      Finset.sum_congr rfl (fun i _ => by rw [hvpow])]
    rw [show (∑ i, (p (e i)) * (v i) ^ (m : ℕ)) = ∑ i, p (e i) * z ^ ((m : ℕ) * (e i : ℕ)) from
      Finset.sum_congr rfl (fun i _ => by rw [hvpow])]
    exact hmatch_m
  -- Step 4 (M94): distinct nodes, matching moments, forces equal weights on `S`.
  have heq := moments_determine_weights hvinj hmatch'
  -- Step 5: conclude `q = p` on all of `range d`: on `S` from `heq`, off `S` both vanish.
  intro x hx
  by_cases hxS : x ∈ S
  · have hxmem : x ∈ Finset.map e.toEmbedding Finset.univ := by
      rw [Finset.map_orderEmbOfFin_univ]; exact hxS
    obtain ⟨i, -, hi⟩ := Finset.mem_map.mp hxmem
    have hei : e i = x := hi
    have := congrFun heq i
    rwa [hei] at this
  · have hqx0 : q x = 0 := by
      by_contra hqx; exact hxS (hqS x hx hqx)
    have hpx0 : p x = 0 := by
      by_contra hpx; exact hxS (hpS x hx hpx)
    rw [hqx0, hpx0]

end ThreePrimesIdentifiabilityFinalM104
