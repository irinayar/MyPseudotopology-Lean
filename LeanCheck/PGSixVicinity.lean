import Mathlib
import LeanCheck.PGXi

/-!
# PGsix: a vicinity set that is not a neighbourhood of the modification (Lean check)

`ξ` is the PG of a group topology and an ideal (`PG.xi`).

* `vicinity_not_neighbourhood` : a double sequence which escapes every member of the ideal gives a set in the
  vicinity filter at `0` which contains no open set of the topological modification around `0`;
* `weakStar_vicinity_not_neighbourhood` : this applies to the weak* topology and the norm bounded sets of a
  dual space which has a weak* null sequence of norm one.

The existence of such a sequence in every infinite-dimensional dual (Josefson, Nissenzweig) is not
formalized here; it is a hypothesis.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology

namespace PG
namespace VicinitySix

theorem vicinity_not_neighbourhood {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] {I : Set (Set G)} (hI : AdmIdeal I) (a : ℕ → G) (b : ℕ → ℕ → G) (a0 : ∀ n, a n ≠ 0)
    (aI : Set.range a ∈ I) (ta : Tendsto a atTop (𝓝 0)) (bI : ∀ n, Set.range (b n) ∈ I)
    (tb : ∀ n, Tendsto (b n) atTop (𝓝 0))
    (esc : ∀ A ∈ I, {n | (A ∩ Set.range fun k => a n + b n k).Nonempty}.Finite) :
    ∃ S ∈ Vxi I 0, ∀ O ⊆ S, (0 : G) ∈ O → ¬ IsOpenXi I O := by
  have sep : ∀ n, ∃ W ∈ 𝓝 (0 : G), ∀ v ∈ W, ∀ w ∈ W, v + w ≠ a n := by
    intro n
    have h1 : ({a n}ᶜ : Set G) ∈ 𝓝 (0 : G) := compl_singleton_mem_nhds (a0 n).symm
    obtain ⟨W, hW, h⟩ := exists_nhds_zero_half h1
    exact ⟨W, hW, fun v hv w hw => h v hv w hw⟩
  choose W hW hsep using sep
  have tail : ∀ n, ∃ K : ℕ, ∀ k, K ≤ k → -(b n k) ∈ W n := by
    intro n
    have h1 : Tendsto (fun k => -(b n k)) atTop (𝓝 0) := by
      have := (tb n).neg
      rwa [neg_zero] at this
    exact eventually_atTop.1 (h1.eventually (hW n))
  choose K hK using tail
  let Z : ℕ → Set G := fun n => (fun k => a n + b n k) '' Set.Ici (K n)
  have off : ∀ n, ∀ y ∈ Z n, y ∉ W n := by
    rintro n _ ⟨k, hk, rfl⟩ hy
    exact hsep n _ hy _ (hK n k hk) (add_neg_cancel_right (a n) (b n k))
  refine ⟨(⋃ n, Z n)ᶜ, ?_, ?_⟩
  · rw [mem_Vxi_zero_iff hI]
    intro B hB h0
    have fin := esc B hB
    have h1 : (⋂ n ∈ fin.toFinset, W n) ∈ 𝓝 (0 : G) :=
      (biInter_finset_mem _).2 fun n _ => hW n
    obtain ⟨y, hyV, hyB, hyS⟩ := mem_closure_iff_nhds.1 h0 _ h1
    rw [Set.mem_compl_iff, not_not, Set.mem_iUnion] at hyS
    obtain ⟨n, hn⟩ := hyS
    have nF : n ∈ fin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      obtain ⟨k, _, hk⟩ := hn
      exact ⟨y, hyB, k, hk⟩
    exact off n y hn (Set.mem_iInter₂.1 hyV n nF)
  · intro O hO h0 hopen
    rw [isOpenXi_iff hI] at hopen
    have ev : ∀ᶠ n in atTop, a n ∈ O := by
      by_contra h
      have h1 : (0 : G) ∈ closure (Set.range a \ O) := by
        refine mem_closure_iff_nhds.2 fun U hU => ?_
        obtain ⟨n, hnO, hnU⟩ := ((not_eventually.1 h).and_eventually (ta.eventually hU)).exists
        exact ⟨a n, hnU, ⟨n, rfl⟩, hnO⟩
      have h2 := hopen _ aI
      rw [Set.eq_empty_iff_forall_notMem] at h2
      exact h2 0 ⟨h1, h0⟩
    obtain ⟨N, hN⟩ := ev.exists
    have rowI : (Set.range fun k => a N + b N k) ∈ I := by
      have h1 := hI.add _ (hI.single (a N)) _ (bI N)
      refine hI.sub _ h1 _ ?_
      rintro _ ⟨k, rfl⟩
      exact Set.mem_image2_of_mem (Set.mem_singleton _) ⟨k, rfl⟩
    have lim : Tendsto (fun k => a N + b N k) atTop (𝓝 (a N)) := by
      have := (tb N).const_add (a N)
      rwa [add_zero] at this
    have ev2 : ∀ᶠ k in atTop, a N + b N k ∈ O := by
      by_contra h
      have h1 : a N ∈ closure ((Set.range fun k => a N + b N k) \ O) := by
        refine mem_closure_iff_nhds.2 fun U hU => ?_
        obtain ⟨k, hkO, hkU⟩ := ((not_eventually.1 h).and_eventually (lim.eventually hU)).exists
        exact ⟨a N + b N k, hkU, ⟨k, rfl⟩, hkO⟩
      have h2 := hopen _ rowI
      rw [Set.eq_empty_iff_forall_notMem] at h2
      exact h2 (a N) ⟨h1, hN⟩
    obtain ⟨k, hk, hkK⟩ := (ev2.and (eventually_ge_atTop (K N))).exists
    exact hO hk (Set.mem_iUnion.2 ⟨N, k, hkK, rfl⟩)

/-! ### The weak* topology of a dual space -/

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The norm bounded subsets of the dual, in the weak* topology. -/
def boundedSets : Set (Set (WeakDual ℝ X)) :=
  {A | ∃ r : ℝ, ∀ φ ∈ A, ‖WeakDual.toStrongDual φ‖ ≤ r}

theorem weakStar_vicinity_not_neighbourhood (e : ℕ → WeakDual ℝ X)
    (norm1 : ∀ n, ‖WeakDual.toStrongDual (e n)‖ = 1) (null : Tendsto e atTop (𝓝 0)) :
    AdmIdeal (boundedSets X) ∧ ∃ S ∈ Vxi (boundedSets X) 0,
      ∀ O ⊆ S, (0 : WeakDual ℝ X) ∈ O → ¬ IsOpenXi (boundedSets X) O := by
  have nsm : ∀ (c : ℝ) (φ : WeakDual ℝ X), ‖WeakDual.toStrongDual (c • φ)‖ = |c| * ‖WeakDual.toStrongDual φ‖ := by
    intro c φ
    rw [map_smul, norm_smul, Real.norm_eq_abs]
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
      refine ⟨‖WeakDual.toStrongDual x‖, fun φ hφ => ?_⟩
      rw [Set.mem_singleton_iff] at hφ
      rw [hφ]
    · rintro ⟨r, hr⟩
      have h1 := hr ((|r| + 1) • e 0) (Set.mem_univ _)
      rw [nsm, norm1, mul_one, abs_of_nonneg (by positivity)] at h1
      have := le_abs_self r
      linarith
    · rintro A ⟨r, hr⟩ B ⟨s, hs⟩
      refine ⟨r + s, ?_⟩
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (hr x hx) (hs y hy))
    · rintro A ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [map_neg, norm_neg]
      exact hr x hx
  refine ⟨hI, ?_⟩
  refine vicinity_not_neighbourhood hI e (fun n k => ((n : ℝ) + 2) • e k) ?_ ?_ null ?_ ?_ ?_
  · intro n h
    have h1 := norm1 n
    rw [h, map_zero, norm_zero] at h1
    exact zero_ne_one h1
  · refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (norm1 n).le
  · intro n
    refine ⟨(n : ℝ) + 2, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [nsm, norm1, mul_one, abs_of_nonneg (by positivity)]
  · intro n
    have := null.const_smul ((n : ℝ) + 2)
    rwa [smul_zero] at this
  · rintro A ⟨r, hr⟩
    refine (Set.finite_Iic ⌈r⌉₊).subset ?_
    rintro n ⟨_, hA, k, rfl⟩
    have h1 := hr _ hA
    have h2 : ((n : ℝ) + 2) - 1 ≤ ‖WeakDual.toStrongDual (e n + ((n : ℝ) + 2) • e k)‖ := by
      rw [map_add]
      have h3 := norm_sub_norm_le (WeakDual.toStrongDual (((n : ℝ) + 2) • e k))
        (-WeakDual.toStrongDual (e n))
      rw [norm_neg, sub_neg_eq_add, add_comm (WeakDual.toStrongDual (((n : ℝ) + 2) • e k)), nsm, norm1, norm1,
        mul_one, abs_of_nonneg (by positivity)] at h3
      exact h3
    have h4 : (n : ℝ) ≤ (⌈r⌉₊ : ℝ) := by
      have := Nat.le_ceil r
      linarith
    exact_mod_cast h4

end VicinitySix
end PG
