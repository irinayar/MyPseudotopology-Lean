import Mathlib
import LeanCheck.PGNineTFValues

/-!
# PGnine, Theorem `thm:unions`: the witness step

If distinct `x i` and distinct `y t` satisfy `x i + y t ∈ R (i + 1)` for `1 ≤ i ≤ t`, then for every
infinite set `J` of depths the union `⋃ j ∈ J, R j` is not translation-finite
(`union_not_tf`). Subsets of translation-finite sets are translation-finite (`tf_subset`), which gives
translation-finiteness of the finite unions from that of the sets `E_j`.
-/

namespace PG
namespace NineUnions
open PG.NineTFValues

theorem tf_subset {S S' : Set ℤ} (h : S ⊆ S') (hS' : TF S') : TF S := by
  intro X hX
  obtain ⟨F, hF, hfin⟩ := hS' X hX
  exact ⟨F, hF, hfin.subset (fun t ht x hx => h (ht x hx))⟩

theorem union_not_tf (R : ℕ → Set ℤ) (x y : ℕ → ℤ) (hx : Function.Injective x)
    (hy : Function.Injective y) (h : ∀ i t, 1 ≤ i → i ≤ t → x i + y t ∈ R (i + 1))
    (J : Set ℕ) (hJ : J.Infinite) : ¬ TF (⋃ j ∈ J, R j) := by
  intro hTF
  set I : Set ℕ := {i | 1 ≤ i ∧ i + 1 ∈ J} with hIdef
  have hI : I.Infinite := by
    have h2 : (J \ {0, 1}).Infinite := hJ.diff (Set.toFinite _)
    have hsub : J \ {0, 1} ⊆ (fun i => i + 1) '' I := by
      intro j hj
      obtain ⟨hjJ, hj01⟩ := hj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hj01
      refine ⟨j - 1, ⟨by omega, ?_⟩, show j - 1 + 1 = j by omega⟩
      have : j - 1 + 1 = j := by omega
      rw [this]; exact hjJ
    exact Set.Infinite.of_image (fun i => i + 1) (h2.mono hsub)
  obtain ⟨F, hF, hfin⟩ := hTF (x '' I) (hI.image hx.injOn)
  classical
  have hidx : ∀ z ∈ F, ∃ i ∈ I, x i = z := fun z hz => hF hz
  choose! ι hιI hιx using hidx
  set N := F.sup ι
  have hsub : y '' {t | N ≤ t ∧ 1 ≤ t} ⊆ {t : ℤ | ∀ z ∈ F, z + t ∈ ⋃ j ∈ J, R j} := by
    rintro _ ⟨t, ⟨hNt, _⟩, rfl⟩ z hz
    have hiI := hιI z hz
    have hle : ι z ≤ N := Finset.le_sup hz
    refine Set.mem_iUnion₂.2 ⟨ι z + 1, hiI.2, ?_⟩
    have := h (ι z) t hiI.1 (by omega)
    rwa [hιx z hz] at this
  have hinf : (y '' {t | N ≤ t ∧ 1 ≤ t}).Infinite := by
    refine Set.Infinite.image hy.injOn ?_
    exact (Set.Ici_infinite (max N 1)).mono (fun t ht => ⟨le_of_max_le_left ht, le_of_max_le_right ht⟩)
  exact hinf (hfin.subset hsub)

end NineUnions
end PG
