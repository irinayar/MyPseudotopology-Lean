import Mathlib
import LeanCheck.PGNineTFValues

/-!
# PGnine, Proposition `prop:tfunionindex`: the index of a union

For every `J ≥ 1` the level-`J` set `Φ(W_{J-1})` of Proposition `prop:tfvalues` splits into the
set `A` of first points of its pieces (powers of `4`) and the set `B` of second points. Both have
no recurring gaps, so all their iterates are translation-finite (index `∞`), while `A ∪ B` has
index exactly `J` (`union_index`).
-/

namespace PG
namespace NineTFUnionIndex
open PG.EightIterFail PG.NineTFValues

/-- a subset of `Φ(W)` whose points are all powers of `4`, or all not, has no recurring gaps -/
theorem gaps_class_empty (W : Set ℕ) (hW : 0 ∉ W) (S : Set ℤ) (hS : S ⊆ PhiZ W)
    (hc : ∀ z ∈ S, ∀ z' ∈ S, (z.toNat ∈ P4 ↔ z'.toNat ∈ P4)) : gaps S = ∅ := by
  ext d
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hd, hinf⟩
  obtain ⟨t, ⟨ht, htd⟩, hbig⟩ := exists_abs_gt _ hinf (6 * |d|)
  have pos : ∀ z ∈ S, 0 ≤ z := by
    intro z hz
    obtain ⟨u, -, hu⟩ := hS hz
    have hu' : (u : ℤ) = z := hu
    omega
  have h0t := pos t ht
  have h0td := pos _ htd
  have hct := hc t ht (t + d) htd
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · rcases sepZ W hW (t + d) t (phiZ_subset W (hS htd)) (phiZ_subset W (hS ht))
        (by linarith) with ⟨-, h1, h2, -⟩ | ⟨h0, -, -, -⟩ | h
    · exact h2 (hct.2 h1)
    · linarith
    · have := abs_nonneg d
      have h1 : |t| ≤ |t + d| + |d| := by
        have := abs_sub (t + d) d; simpa using this
      rw [abs_of_neg hneg] at hbig h1
      have : t - (t + d) = -d := by ring
      rw [this] at h
      linarith
  · rcases sepZ W hW t (t + d) (phiZ_subset W (hS ht)) (phiZ_subset W (hS htd))
        (by linarith) with ⟨-, h1, h2, -⟩ | ⟨h0, -, -, -⟩ | h
    · exact h2 (hct.1 h1)
    · linarith
    · have := abs_nonneg d
      have : t + d - t = d := by ring
      rw [this, ← abs_of_pos hpos] at h
      linarith

theorem tf_all_iter (W : Set ℕ) (hW : 0 ∉ W) (S : Set ℤ) (hS : S ⊆ PhiZ W)
    (hc : ∀ z ∈ S, ∀ z' ∈ S, (z.toNat ∈ P4 ↔ z'.toNat ∈ P4)) (j : ℕ) : TF (gaps^[j] S) := by
  cases j with
  | zero => exact tf_mono (hS.trans (phiZ_subset W)) (tf_symZ_phi W hW)
  | succ j =>
    rw [Function.iterate_succ_apply, gaps_class_empty W hW S hS hc]
    exact tf_index_infty j

/-- every finite index `J ≥ 1` is the index of a union of two sets of index `∞` -/
theorem union_index (J : ℕ) (hJ : 1 ≤ J) :
    ∃ A B : Set ℤ, (∀ j, TF (gaps^[j] A)) ∧ (∀ j, TF (gaps^[j] B)) ∧
      (∀ j < J, TF (gaps^[j] (A ∪ B))) ∧ ¬ TF (gaps^[J] (A ∪ B)) := by
  set V := W (J - 1) with hV
  have hV0 : 0 ∉ V := W_zero_not_mem _
  refine ⟨{z | z ∈ PhiZ V ∧ z.toNat ∈ P4}, {z | z ∈ PhiZ V ∧ z.toNat ∉ P4}, ?_, ?_, ?_⟩
  · exact tf_all_iter V hV0 _ (fun z hz => hz.1)
      (fun z hz z' hz' => ⟨fun _ => hz'.2, fun _ => hz.2⟩)
  · exact tf_all_iter V hV0 _ (fun z hz => hz.1)
      (fun z hz z' hz' => ⟨fun h => absurd h hz.2, fun h => absurd h hz'.2⟩)
  · have hU : {z | z ∈ PhiZ V ∧ z.toNat ∈ P4} ∪ {z | z ∈ PhiZ V ∧ z.toNat ∉ P4} = PhiZ V := by
      ext z
      constructor
      · rintro (h | h)
        · exact h.1
        · exact h.1
      · intro h
        by_cases hz : z.toNat ∈ P4
        · exact Or.inl ⟨h, hz⟩
        · exact Or.inr ⟨h, hz⟩
    rw [hU]
    refine ⟨?_, ?_⟩
    · intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact tf_mono (phiZ_subset _) (tf_symZ_phi _ hV0)
      · rw [hV, gaps_iter J j hj0 hj.le]
        have : J - j = (J - j - 1) + 1 := by omega
        rw [this]
        exact tf_symZ_phi _ (W_zero_not_mem _)
    · rw [hV, gaps_iter J J hJ le_rfl, Nat.sub_self]
      show ¬ TF (symZ W0)
      rw [symZ_W0]; exact not_tf_ne_zero

end NineTFUnionIndex
end PG
