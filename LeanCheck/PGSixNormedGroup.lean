import Mathlib
import LeanCheck.PGXi
import LeanCheck.PGSixVicinity

/-!
# PGsix: Corollary `cor:normedseq` for an arbitrary Hausdorff group topology (Lean check)

`X` is a real normed space. A second topology, a Hausdorff group topology, is put on the type synonym
`Tw X`, so that it cannot be confused with the norm topology of `X`. The ideal consists of the norm bounded
sets. If a sequence of vectors of norm `1` tends to `0` for the group topology, then some member of the
vicinity filter at `0` contains no open set of the topological modification around `0`.

Only the continuity of `x ↦ (n + 2) • x` (a natural-number multiple) is used, not a vector space topology.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology

namespace PG
namespace NormedGroupSix

/-- The underlying group of `X`, to carry a second topology. -/
def Tw (X : Type*) := X

instance (X : Type*) [NormedAddCommGroup X] : AddCommGroup (Tw X) :=
  inferInstanceAs (AddCommGroup X)

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The norm of an element of `Tw X`. -/
def nrm (x : Tw X) : ℝ := ‖(show X from x)‖

/-- The norm bounded subsets of `Tw X`. -/
def boundedSets : Set (Set (Tw X)) :=
  {A | ∃ r : ℝ, ∀ φ ∈ A, nrm X φ ≤ r}

theorem nrm_add (x y : Tw X) : nrm X (x + y) ≤ nrm X x + nrm X y :=
  norm_add_le (show X from x) (show X from y)

theorem nrm_neg (x : Tw X) : nrm X (-x) = nrm X x :=
  norm_neg (show X from x)

theorem nrm_nsmul (m : ℕ) (x : Tw X) : nrm X (m • x) = (m : ℝ) * nrm X x := by
  have h : ((show X from (m • x : Tw X))) = (m : ℝ) • (show X from x) := by
    change (m • (show X from x)) = _
    exact (Nat.cast_smul_eq_nsmul ℝ m _).symm
  unfold nrm
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem nrm_zero : nrm X (0 : Tw X) = 0 :=
  norm_zero (E := X)

theorem nrm_lower (x y : Tw X) : nrm X y - nrm X x ≤ nrm X (x + y) := by
  have h := nrm_add X (x + y) (-x)
  rw [nrm_neg, add_neg_cancel_comm] at h
  linarith

theorem group_vicinity_not_neighbourhood [TopologicalSpace (Tw X)] [IsTopologicalAddGroup (Tw X)]
    [T2Space (Tw X)] (e : ℕ → Tw X) (norm1 : ∀ n, nrm X (e n) = 1) (null : Tendsto e atTop (𝓝 0)) :
    AdmIdeal (boundedSets X) ∧ ∃ S ∈ Vxi (boundedSets X) 0,
      ∀ O ⊆ S, (0 : Tw X) ∈ O → ¬ IsOpenXi (boundedSets X) O := by
  have hI : AdmIdeal (boundedSets X) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro A ⟨r, hr⟩ B hB
      exact ⟨r, fun φ hφ => hr φ (hB hφ)⟩
    · rintro A ⟨r, hr⟩ B ⟨s, hs⟩
      refine ⟨max r s, fun φ hφ => ?_⟩
      rcases hφ with h | h
      · exact (hr φ h).trans (le_max_left _ _)
      · exact (hs φ h).trans (le_max_right _ _)
    · intro x
      refine ⟨nrm X x, fun φ hφ => ?_⟩
      rw [Set.mem_singleton_iff] at hφ
      rw [hφ]
    · rintro ⟨r, hr⟩
      obtain ⟨m, hm⟩ := exists_nat_gt r
      have h1 := hr (m • e 0) (Set.mem_univ _)
      rw [nrm_nsmul, norm1, mul_one] at h1
      linarith
    · rintro A ⟨r, hr⟩ B ⟨s, hs⟩
      refine ⟨r + s, ?_⟩
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact (nrm_add X x y).trans (add_le_add (hr x hx) (hs y hy))
    · rintro A ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [nrm_neg]
      exact hr x hx
  refine ⟨hI, ?_⟩
  refine VicinitySix.vicinity_not_neighbourhood hI e (fun n k => (n + 2) • e k) ?_ ?_ null ?_ ?_ ?_
  · intro n h
    have h1 := norm1 n
    rw [h, nrm_zero] at h1
    exact zero_ne_one h1
  · refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (norm1 n).le
  · intro n
    refine ⟨(n : ℝ) + 2, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [nrm_nsmul, norm1, mul_one]
    push_cast
    exact le_refl _
  · intro n
    have h := ((continuous_nsmul (n + 2)).tendsto (0 : Tw X)).comp null
    rw [nsmul_zero] at h
    exact h
  · rintro A ⟨r, hr⟩
    refine (Set.finite_Iic ⌈r⌉₊).subset ?_
    rintro n ⟨_, hA, k, rfl⟩
    have h1 := hr _ hA
    have h2 : ((n : ℝ) + 2) - 1 ≤ nrm X (e n + (n + 2) • e k) := by
      have h3 := nrm_lower X (e n) ((n + 2) • e k)
      rw [nrm_nsmul, norm1, norm1, mul_one] at h3
      push_cast at h3
      linarith
    have h4 : (n : ℝ) ≤ (⌈r⌉₊ : ℝ) := by
      have := Nat.le_ceil r
      linarith
    exact_mod_cast h4

end NormedGroupSix
end PG
