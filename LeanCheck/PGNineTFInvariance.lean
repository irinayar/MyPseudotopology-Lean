import Mathlib
import LeanCheck.PGNineTFValues

/-!
# PGnine, Proposition `prop:tfinvariance`: invariance of the translation-finiteness index

* `tf_iter_anti`: if `B' ⊆ B` and `R^j(B)` is translation-finite, so is `R^j(B')`.
* `gaps_union_finite`, `gaps_diff_finite`, `tf_union_finite_iff`, `tf_diff_finite_iff`,
  `iter_union_finite`, `iter_diff_finite`: finite changes of `B` change neither `R(B)` nor
  translation-finiteness.
* `gaps_shift`, `tf_shift_iff`, `iter_shift`: the same for translates `B + a`.
-/

namespace PG
namespace NineTFInvariance
open PG.EightIterFail PG.NineTFValues

theorem iter_mono (j : ℕ) {S S' : Set ℤ} (h : S ⊆ S') : gaps^[j] S ⊆ gaps^[j] S' := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact gaps_mono ih

theorem tf_iter_anti {B' B : Set ℤ} (h : B' ⊆ B) (j : ℕ) (hT : TF (gaps^[j] B)) :
    TF (gaps^[j] B') :=
  tf_mono (iter_mono j h) hT

theorem gaps_union_finite (B F : Set ℤ) (hF : F.Finite) : gaps (B ∪ F) = gaps B := by
  apply Set.Subset.antisymm _ (gaps_mono Set.subset_union_left)
  rintro d ⟨hd, hinf⟩
  refine ⟨hd, ?_⟩
  have hfin : (F ∪ (fun x => x - d) '' F).Finite := hF.union (hF.image _)
  refine (hinf.diff hfin).mono ?_
  rintro t ⟨⟨h1, h2⟩, h3⟩
  simp only [Set.mem_union, Set.mem_image, not_or, not_exists, not_and] at h3
  refine ⟨?_, ?_⟩
  · rcases h1 with h1 | h1
    · exact h1
    · exact absurd h1 h3.1
  · rcases h2 with h2 | h2
    · exact h2
    · exact absurd (by ring) (h3.2 _ h2)

theorem gaps_diff_finite (B F : Set ℤ) (hF : F.Finite) : gaps (B \ F) = gaps B := by
  have e : B = (B \ F) ∪ (B ∩ F) := (Set.diff_union_inter B F).symm
  conv_rhs => rw [e]
  exact (gaps_union_finite _ _ (hF.subset Set.inter_subset_right)).symm

theorem tf_union_finite (B F : Set ℤ) (hF : F.Finite) (hB : TF B) : TF (B ∪ F) := by
  intro X hX
  obtain ⟨G, hG, hfin⟩ := hB X hX
  refine ⟨G, hG, ?_⟩
  have hfin2 : (⋃ x ∈ G, (fun y => y - x) '' F).Finite :=
    Set.Finite.biUnion G.finite_toSet (fun x _ => hF.image _)
  refine (hfin.union hfin2).subset ?_
  intro t ht
  by_cases h : ∀ x ∈ G, x + t ∈ B
  · exact Or.inl h
  · push Not at h
    obtain ⟨x, hx, hxB⟩ := h
    have : x + t ∈ F := by
      rcases ht x hx with h1 | h1
      · exact absurd h1 hxB
      · exact h1
    exact Or.inr (Set.mem_iUnion₂.2 ⟨x, hx, ⟨x + t, this, by ring⟩⟩)

theorem tf_union_finite_iff (B F : Set ℤ) (hF : F.Finite) : TF (B ∪ F) ↔ TF B :=
  ⟨tf_mono Set.subset_union_left, tf_union_finite B F hF⟩

theorem tf_diff_finite_iff (B F : Set ℤ) (hF : F.Finite) : TF (B \ F) ↔ TF B := by
  refine ⟨fun h => ?_, tf_mono Set.diff_subset⟩
  exact tf_mono (fun x hx => by
    by_cases hxF : x ∈ F
    · exact Or.inr hxF
    · exact Or.inl ⟨hx, hxF⟩) (tf_union_finite (B \ F) F hF h)

theorem iter_union_finite (B F : Set ℤ) (hF : F.Finite) (j : ℕ) :
    gaps^[j + 1] (B ∪ F) = gaps^[j + 1] B := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, gaps_union_finite B F hF]

theorem iter_diff_finite (B F : Set ℤ) (hF : F.Finite) (j : ℕ) :
    gaps^[j + 1] (B \ F) = gaps^[j + 1] B := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, gaps_diff_finite B F hF]

/-- The translate `B + a`. -/
def shift (B : Set ℤ) (a : ℤ) : Set ℤ := {x | x - a ∈ B}

theorem gaps_shift (B : Set ℤ) (a : ℤ) : gaps (shift B a) = gaps B := by
  ext d
  have key : {t : ℤ | t ∈ shift B a ∧ t + d ∈ shift B a} =
      (fun u => u + a) '' {u : ℤ | u ∈ B ∧ u + d ∈ B} := by
    ext t
    simp only [shift, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨t - a, ⟨h1, by convert h2 using 1; ring⟩, by ring⟩
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      exact ⟨by simpa using h1, by convert h2 using 1; ring⟩
  simp only [gaps, Set.mem_setOf_eq, key,
    Set.infinite_image_iff (add_left_injective a).injOn]

theorem tf_shift (S : Set ℤ) (a : ℤ) (hS : TF S) : TF (shift S a) := by
  intro X hX
  obtain ⟨G, hG, hfin⟩ := hS X hX
  refine ⟨G, hG, ?_⟩
  refine (hfin.image (fun u => u + a)).subset ?_
  intro t ht
  refine ⟨t - a, fun x hx => ?_, by ring⟩
  have := ht x hx
  simp only [shift, Set.mem_setOf_eq] at this
  convert this using 1; ring

theorem shift_shift (S : Set ℤ) (a : ℤ) : shift (shift S a) (-a) = S := by
  ext x; simp [shift]

theorem tf_shift_iff (S : Set ℤ) (a : ℤ) : TF (shift S a) ↔ TF S := by
  refine ⟨fun h => ?_, tf_shift S a⟩
  have := tf_shift (shift S a) (-a) h
  rwa [shift_shift] at this

theorem iter_shift (B : Set ℤ) (a : ℤ) (j : ℕ) :
    gaps^[j + 1] (shift B a) = gaps^[j + 1] B := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, gaps_shift]

end NineTFInvariance
end PG
