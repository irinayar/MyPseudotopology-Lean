import LeanCheck.PVGThreeLevelBase
import LeanCheck.PVGThreeBaire

/-!
# PVGthree: finite coverings by levels

New audit-owned formalization. Level indices start at one, while `L` and `sT`
retain the zero-based indexing of the existing development.
-/

open Filter Topology Set
open scoped Pointwise

set_option maxHeartbeats 1000000

namespace PVG
namespace Three
open Two Q95 Lac

/-- The admissible width sequences of Theorem 4.23. -/
def UnboundedWidths (h : ℕ → ℕ) : Prop :=
  Monotone h ∧ (∀ i, 1 ≤ h i) ∧ Tendsto h atTop atTop

/-- A uniform finite level covering of the distant positions outside the last window. -/
def LevelCondition (L : ℕ → ℕ) (good : ℕ → Finset ℕ → Prop) (h : ℕ → ℕ) : Prop :=
  ∃ I : ℕ, 0 < I ∧ ∃ p1 : ℕ, ∀ P : Finset ℕ,
    (∀ p ∈ P, p1 ≤ p) → (∀ p ∈ P, Out L (h I) p) →
      LevelCov (fun i => good (h i)) 0 I P

/-- Combining two shifted covers doubles the budget at the next level. -/
lemma levelCov_merge_shift {good : ℕ → Finset ℕ → Prop} {c : ℕ}
    {B B' : Finset ℕ}
    (hB : LevelCov (fun i => good (i + 1)) 0 c B)
    (hB' : LevelCov (fun i => good (i + 1)) 0 c B') :
    LevelCov good 0 (c + 1) (B ∪ B') := by
  classical
  obtain ⟨E, hg, hn, hc⟩ := hB
  obtain ⟨E', hg', hn', hc'⟩ := hB'
  refine ⟨fun i => if 2 ≤ i then E (i - 1) ∪ E' (i - 1) else ∅, ?_, ?_, ?_⟩
  · intro i e he
    by_cases hi : 2 ≤ i
    · simp only [hi, ↓reduceIte, Finset.mem_union] at he
      rcases he with he | he
      · obtain ⟨h1, h2, h3⟩ := hg (i - 1) e he
        exact ⟨by omega, by omega, by simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using h3⟩
      · obtain ⟨h1, h2, h3⟩ := hg' (i - 1) e he
        exact ⟨by omega, by omega, by simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using h3⟩
    · simp [hi] at he
  · intro i
    by_cases hi : 2 ≤ i
    · simp only [hi, ↓reduceIte, Nat.sub_zero]
      calc (E (i - 1) ∪ E' (i - 1)).card ≤ (E (i - 1)).card + (E' (i - 1)).card := Finset.card_union_le _ _
        _ ≤ 2 ^ (i - 1) + 2 ^ (i - 1) := by simpa using Nat.add_le_add (hn (i - 1)) (hn' (i - 1))
        _ = 2 ^ i := by rw [← mul_two, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ i)]
    · simp [hi]
  · intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨i, e, he, hpe⟩ := hc p hp
      have hi := (hg i e he).1
      refine ⟨i + 1, e, ?_, hpe⟩
      simp only [show 2 ≤ i + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      exact Finset.mem_union_left _ he
    · obtain ⟨i, e, he, hpe⟩ := hc' p hp
      have hi := (hg' i e he).1
      refine ⟨i + 1, e, ?_, hpe⟩
      simp only [show 2 ≤ i + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      exact Finset.mem_union_right _ he

lemma out_width_mono {L : ℕ → ℕ} {h h' p : ℕ} (hh : h ≤ h')
    (hp : Out L h' p) : Out L h p := by
  intro k h1 h2
  exact hp k (by omega) h2

/-- The finite slots available in the first `I` levels. -/
abbrev LevelSlots (I : ℕ) := Σ i : Fin I, Fin (2 ^ (i.val + 1))

noncomputable def enumSets (A : Finset (Finset ℕ)) (j : ℕ) : Finset ℕ :=
  if hj : j < Fintype.card A then ((Fintype.equivFin A).symm ⟨j, hj⟩).val else ∅

lemma enumSets_mem_or_empty (A : Finset (Finset ℕ)) (j : ℕ) :
    enumSets A j ∈ A ∨ enumSets A j = ∅ := by
  classical
  unfold enumSets
  split_ifs with hj
  · exact Or.inl ((Fintype.equivFin A).symm ⟨j, hj⟩).property
  · exact Or.inr rfl

lemma enumSets_surj (A : Finset (Finset ℕ)) (E : Finset ℕ) (hE : E ∈ A) :
    ∃ j, j < A.card ∧ enumSets A j = E := by
  classical
  let j := Fintype.equivFin A ⟨E, hE⟩
  have hj : j.val < Fintype.card A := j.isLt
  refine ⟨j.val, by simpa using hj, ?_⟩
  simp only [enumSets, hj, ↓reduceDIte]
  exact congrArg Subtype.val ((Fintype.equivFin A).symm_apply_apply ⟨E, hE⟩)

/-- Enumerate the sets of a level cover in the exact finite slot budgets. -/
lemma levelCov_slots {good : ℕ → Finset ℕ → Prop} {I : ℕ} {P : Finset ℕ}
    (hempty : ∀ i, good i ∅) (hc : LevelCov good 0 I P) :
    ∃ Q : LevelSlots I → Finset ℕ, (∀ s, good (s.1.val + 1) (Q s)) ∧
      ∀ p ∈ P, ∃ s, p ∈ Q s := by
  classical
  obtain ⟨E, hg, hcard, hcover⟩ := hc
  let Q : LevelSlots I → Finset ℕ := fun s => enumSets (E (s.1.val + 1)) s.2.val
  refine ⟨Q, fun s => ?_, fun p hp => ?_⟩
  · rcases enumSets_mem_or_empty (E (s.1.val + 1)) s.2.val with hmem | he
    · exact (hg _ _ hmem).2.2
    · change good (s.1.val + 1) (enumSets (E (s.1.val + 1)) s.2.val)
      rw [he]
      exact hempty _
  · obtain ⟨i, e, he, hpe⟩ := hcover p hp
    obtain ⟨hi, hiI, _⟩ := hg i e he
    obtain ⟨j, hj, hje⟩ := enumSets_surj (E i) e he
    have hjbound : j < 2 ^ i := lt_of_lt_of_le hj (by simpa using hcard i)
    let ii : Fin I := ⟨i - 1, by omega⟩
    have hii : ii.val + 1 = i := by dsimp [ii]; omega
    let jj : Fin (2 ^ (ii.val + 1)) := ⟨j, by simpa [hii] using hjbound⟩
    refine ⟨⟨ii, jj⟩, ?_⟩
    change p ∈ enumSets (E (ii.val + 1)) j
    rw [hii, hje]
    exact hpe

/-- A hereditary level cover can be replaced by a genuine partition in its slots. -/
lemma levelCov_partition {good : ℕ → Finset ℕ → Prop} {I : ℕ} {P : Finset ℕ}
    (hI : 0 < I) (hempty : ∀ i, good i ∅)
    (hsub : ∀ i {Q Q' : Finset ℕ}, Q' ⊆ Q → good i Q → good i Q')
    (hc : LevelCov good 0 I P) :
    ∃ col : ℕ → LevelSlots I, ∀ s, good (s.1.val + 1) (P.filter fun p => col p = s) := by
  classical
  obtain ⟨Q, hQ, hcover⟩ := levelCov_slots hempty hc
  have hchoice : ∀ p : ℕ, ∃ s : LevelSlots I, p ∈ P → p ∈ Q s := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨s, hs⟩ := hcover p hp
      exact ⟨s, fun _ => hs⟩
    · exact ⟨⟨⟨0, hI⟩, ⟨0, by positivity⟩⟩, fun h => False.elim (hp h)⟩
  choose col hcol using hchoice
  refine ⟨col, fun s => hsub _ ?_ (hQ s)⟩
  intro p hp
  obtain ⟨hpP, hps⟩ := Finset.mem_filter.1 hp
  rw [← hps]
  exact hcol p hpP

/-- Descending summation of all finite levels fits the initial neighbourhood. -/
lemma level_sum_mem (U : ℕ → Set ℝ) (hzero : ∀ i, (0 : ℝ) ∈ U i)
    (hstep : ∀ i, ∀ f : Fin (2 ^ (i + 1)) → ℝ, (∀ j, f j ∈ U (i + 1)) →
      ∀ t ∈ U (i + 1), (∑ j, f j) + t ∈ U i)
    (f : ∀ i : ℕ, Fin (2 ^ (i + 1)) → ℝ)
    (hf : ∀ i j, f i j ∈ U (i + 1)) (r d : ℕ) :
    (∑ i ∈ Finset.range d, ∑ j, f (r + i) j) ∈ U r := by
  induction d generalizing r with
  | zero => simpa using hzero r
  | succ d ih =>
    rw [Finset.sum_range_succ']
    have htail : (∑ i ∈ Finset.range d, ∑ j, f (r + (i + 1)) j) ∈ U (r + 1) := by
      have heq : (∑ i ∈ Finset.range d, ∑ j, f (r + (i + 1)) j) =
          ∑ i ∈ Finset.range d, ∑ j, f (r + 1 + i) j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show r + (i + 1) = r + 1 + i by omega]
      rw [heq]
      exact ih (r + 1)
    simpa [add_comm] using hstep r (f r) (hf r) _ htail

/-- The analytic sufficiency argument for any hereditary serving relation. -/
theorem level_condition_filter (L : ℕ → ℕ) (hL : StrictMono L)
    (good : ℕ → Finset ℕ → Prop) (hempty : ∀ h, good h ∅)
    (hsub : ∀ h {Q Q' : Finset ℕ}, Q' ⊆ Q → good h Q → good h Q')
    (hcriterion : ∀ h, UnboundedWidths h → LevelCondition L good h)
    (N : Filter ℝ)
    (hhalf : ∀ W ∈ N, ∃ V ∈ N, (∀ x ∈ V, -x ∈ V) ∧ ∀ x ∈ V, ∀ y ∈ V, x + y ∈ W)
    (heu : euclidNhds 0 ≤ N)
    (hunif : ∀ V ∈ N, ∃ h0 : ℕ, ∀ h, h0 ≤ h → ∃ F : Finset ℝ,
      ∀ Q : Finset ℕ, good h Q → ∃ f ∈ F, (∑ p ∈ Q, (2 : ℝ) ^ p) - f ∈ V)
    (W : Set ℝ) (hW : W ∈ N) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ F : Finset ℝ, ∀ x : ℝ,
      (∀ k, dint (dyseq L k * x) ≤ ε) → ∃ f ∈ F, x - f ∈ W := by
  classical
  obtain ⟨V, hV, hsym, h8⟩ := eight N hhalf W hW
  have h0V : (0 : ℝ) ∈ V := mem_of_mem_nhds (heu hV)
  have hnext : ∀ i : ℕ, ∀ A : {A : Set ℝ // A ∈ N},
      ∃ B : {A : Set ℝ // A ∈ N}, ∀ f : Fin (2 ^ (i + 1) + 1) → ℝ,
        (∀ j, f j ∈ B.val) → (∑ j, f j) ∈ A.val := by
    intro i A
    obtain ⟨B, hB, hsum⟩ := halves_fin N hhalf heu (2 ^ (i + 1) + 1) A.val A.property
    exact ⟨⟨B, hB⟩, hsum⟩
  choose next hnext using hnext
  let seq : ℕ → {A : Set ℝ // A ∈ N} := fun i => Nat.rec ⟨V, hV⟩ (fun i A => next i A) i
  let U : ℕ → Set ℝ := fun i => (seq i).val
  have hUN : ∀ i, U i ∈ N := fun i => (seq i).property
  have hzero : ∀ i, (0 : ℝ) ∈ U i := fun i => mem_of_mem_nhds (heu (hUN i))
  have hstep : ∀ i, ∀ f : Fin (2 ^ (i + 1)) → ℝ, (∀ j, f j ∈ U (i + 1)) →
      ∀ t ∈ U (i + 1), (∑ j, f j) + t ∈ U i := by
    intro i f hf t ht
    have hh := hnext i (seq i) (Fin.cases t f) (by
      intro j
      refine Fin.cases ht (fun j => hf j) j)
    simpa [Fin.sum_univ_succ, add_comm] using hh
  have hh0 : ∀ i, ∃ h0 : ℕ, ∀ h, h0 ≤ h → ∃ F : Finset ℝ,
      ∀ Q : Finset ℕ, good h Q → ∃ f ∈ F, (∑ p ∈ Q, (2 : ℝ) ^ p) - f ∈ U i :=
    fun i => hunif (U i) (hUN i)
  choose h0 hh0 using hh0
  let h : ℕ → ℕ := fun i => (Finset.range (i + 1)).sup h0 + i + 1
  have hhmono : Monotone h := by
    intro i j hij
    have hs : (Finset.range (i + 1)).sup h0 ≤ (Finset.range (j + 1)).sup h0 :=
      Finset.sup_mono (Finset.range_mono (by omega))
    dsimp [h]
    omega
  have hhpos : ∀ i, 1 ≤ h i := fun i => by dsimp [h]; omega
  have hhi : ∀ i, i ≤ h i := fun i => by dsimp [h]; omega
  have hhtop : Tendsto h atTop atTop := tendsto_atTop.2 fun b =>
    eventually_atTop.2 ⟨b, fun i hi => hi.trans (hhi i)⟩
  have hhlarge : ∀ i, h0 i ≤ h i := by
    intro i
    have hs : h0 i ≤ (Finset.range (i + 1)).sup h0 := Finset.le_sup (f := h0) (by simp)
    dsimp [h]
    omega
  obtain ⟨I, hI, p1, hcover⟩ := hcriterion h ⟨hhmono, hhpos, hhtop⟩
  have hF : ∀ i, ∃ F : Finset ℝ, ∀ Q : Finset ℕ, good (h i) Q →
      ∃ f ∈ F, (∑ p ∈ Q, (2 : ℝ) ^ p) - f ∈ U i := fun i => hh0 i (h i) (hhlarge i)
  choose F hF using hF
  let FF : Finset ℝ := (Fintype.piFinset fun s : LevelSlots I => F (s.1.val + 1)).image fun f => ∑ s, f s
  have hall : ∀ P : Finset ℕ, (∀ p ∈ P, p1 ≤ p) → (∀ p ∈ P, Out L (h I) p) →
      ∃ f ∈ FF, (∑ p ∈ P, (2 : ℝ) ^ p) - f ∈ V := by
    intro P hP hout
    obtain ⟨col, hcol⟩ := levelCov_partition hI (fun i => hempty (h i))
      (fun i => hsub (h i)) (hcover P hP hout)
    have hcell : ∀ s : LevelSlots I, ∃ f ∈ F (s.1.val + 1),
        (∑ p ∈ P.filter (fun p => col p = s), (2 : ℝ) ^ p) - f ∈ U (s.1.val + 1) :=
      fun s => hF _ _ (hcol s)
    choose f hf hmem using hcell
    refine ⟨∑ s, f s, Finset.mem_image.2 ⟨f, Fintype.mem_piFinset.2 hf, rfl⟩, ?_⟩
    let err : LevelSlots I → ℝ := fun s => (∑ p ∈ P.filter (fun p => col p = s), (2 : ℝ) ^ p) - f s
    have heq : (∑ p ∈ P, (2 : ℝ) ^ p) - ∑ s, f s = ∑ s, err s := by
      dsimp [err]
      rw [Finset.sum_sub_distrib, Finset.sum_fiberwise]
    rw [heq]
    let errs : ∀ i : ℕ, Fin (2 ^ (i + 1)) → ℝ := fun i j =>
      if hi : i < I then err ⟨⟨i, hi⟩, j⟩ else 0
    have herrs : ∀ i j, errs i j ∈ U (i + 1) := by
      intro i j
      dsimp [errs]
      split_ifs with hi
      · exact hmem ⟨⟨i, hi⟩, j⟩
      · exact hzero (i + 1)
    have hsum := level_sum_mem U hzero hstep errs herrs 0 I
    have hsum_eq : (∑ s : LevelSlots I, err s) = ∑ i ∈ Finset.range I, ∑ j, errs i j := by
      rw [Fintype.sum_sigma]
      calc (∑ i : Fin I, ∑ j, err ⟨i, j⟩) = ∑ i : Fin I, ∑ j, errs i.val j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [errs, i.isLt, ↓reduceDIte]
        _ = _ := Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (2 ^ (i + 1)), errs i j) I
    rw [hsum_eq]
    have hsum_eq_zero : (∑ i ∈ Finset.range I, ∑ j, errs (0 + i) j) =
        ∑ i ∈ Finset.range I, ∑ j, errs i j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.zero_add]
    rw [hsum_eq_zero] at hsum
    exact hsum
  obtain ⟨K, hK⟩ : ∃ K, p1 + h I + 2 ≤ L K := ⟨p1 + h I + 2, hL.id_le _⟩
  obtain ⟨H, hH⟩ := tb_interval N heu (2 ^ L K + 1) V hV
  let G := ((FF ×ˢ FF) ×ˢ H).image fun p => p.1.1 - p.1.2 + p.2
  refine ⟨((2 : ℝ) ^ (h I + 3))⁻¹, by positivity, G, fun x hx => ?_⟩
  have hxx : ∀ k, dint (x / 2 ^ L k) ≤ ((2 : ℝ) ^ (h I + 3))⁻¹ := by
    intro k
    simpa [dyseq_mul] using hx k
  obtain ⟨s1, s2, hs1, hs2, herr⟩ := split_near L hL (h I) K (by omega) x hxx
  obtain ⟨g1, hg1, k1⟩ := hall s1 (fun p hp => by have := (hs1 p hp).1; omega) fun p hp => (hs1 p hp).2
  obtain ⟨g2, hg2, k2⟩ := hall s2 (fun p hp => by have := (hs2 p hp).1; omega) fun p hp => (hs2 p hp).2
  obtain ⟨e, he, k3⟩ := hH _ (abs_le.1 herr)
  refine ⟨g1 - g2 + e, Finset.mem_image.2 ⟨((g1, g2), e),
    Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨hg1, hg2⟩, he⟩, rfl⟩, ?_⟩
  have hform : x - (g1 - g2 + e) =
      (((∑ p ∈ s1, (2 : ℝ) ^ p) - g1) + -((∑ p ∈ s2, (2 : ℝ) ^ p) - g2)) +
      ((x - ((∑ p ∈ s1, (2 : ℝ) ^ p) - ∑ p ∈ s2, (2 : ℝ) ^ p) - e) + 0) +
      ((0 + 0) + (0 + 0)) := by ring
  rw [hform]
  exact h8 _ k1 _ (hsym _ k2) _ k3 _ h0V _ h0V _ h0V _ h0V _ h0V

end Three
end PVG
