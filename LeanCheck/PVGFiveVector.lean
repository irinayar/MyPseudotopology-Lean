import Mathlib
import LeanCheck.PVGFiveServing

/-!
# Which multiplications are continuous for `γ_A` (Lean check)

`s n > 0`, monotone, with `s n / s (n+1) → 0`, and `α` enumerates a countable subgroup `A ≠ 0`.

* `mul_continuous_iff`: `x ↦ c x` is continuous for `γ_A` exactly when `c A ⊆ A`.
* `not_all_mul_continuous`: some multiplication is not continuous, so `γ_A` is a group topology
  that is not a vector group topology.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

namespace PVGFive
namespace Serving

open Filter Topology Set
open PVG.Q95 (bohrTop)
open PVGFour.Duality (E Sset)

set_option warn.classDefReducibility false

variable (s α : ℕ → ℝ)

lemma usual_mul (c : ℝ) : @Continuous ℝ ℝ usual usual (fun x => c * x) :=
  continuous_const_mul c

lemma induced_mul_group (c : ℝ) (hg : @IsTopologicalAddGroup ℝ (gamA s α) _) :
    @IsTopologicalAddGroup ℝ (TopologicalSpace.induced (fun x : ℝ => c * x) (gamA s α)) _ := by
  let := gamA s α
  have := hg
  exact isTopologicalAddGroup_induced (AddMonoidHom.mulLeft c)

/-- `x ↦ c x` is continuous for `γ_A` exactly when `c A ⊆ A`. -/
theorem mul_continuous_iff (A : AddSubgroup ℝ) (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0)) (hα : range α = (A : Set ℝ))
    (hA : A ≠ ⊥) (c : ℝ) :
    @Continuous ℝ ℝ (gamA s α) (gamA s α) (fun x => c * x) ↔ ∀ a ∈ A, c * a ∈ A := by
  have hg := gamA_group s α A hpos hmono hq hα hA
  constructor
  · intro hc a ha
    refine (tb_dil_gammaA_iff s α A hpos hmono hq hα hA (c * a)).1 fun W hW => ?_
    have hW' : (fun x : ℝ => c * x) ⁻¹' W ∈ @nhds ℝ (gamA s α) 0 := by
      have h := @Continuous.tendsto ℝ ℝ (gamA s α) (gamA s α) _ hc 0
      rw [mul_zero] at h
      exact h hW
    obtain ⟨F, hF⟩ := (tb_dil_gammaA_iff s α A hpos hmono hq hα hA a).2 ha _ hW'
    refine ⟨F.image fun f => c * f, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨f, hfF, hf⟩ := hF _ ⟨u, hu, rfl⟩
    refine ⟨c * f, Finset.mem_image_of_mem _ hfF, ?_⟩
    have h1 : c * a * u - c * f = c * (a * u - f) := by ring
    show c * a * u - c * f ∈ W
    rw [h1]
    exact hf
  · intro h
    rcases eq_or_ne c 0 with rfl | hc
    · have h0 : (fun x : ℝ => (0 : ℝ) * x) = fun _ => (0 : ℝ) := funext fun x => zero_mul x
      rw [h0]
      exact @continuous_const ℝ ℝ (gamA s α) (gamA s α) 0
    · -- the topology pulled back by `x ↦ c x`; it is written out each time, so that no second
      -- topology of the line becomes a local instance
      have hg' : @IsTopologicalAddGroup ℝ
          (TopologicalSpace.induced (fun x : ℝ => c * x) (gamA s α)) _ :=
        induced_mul_group s α c hg
      have hu : usual ≤ TopologicalSpace.induced (fun x : ℝ => c * x) (gamA s α) :=
        continuous_iff_le_induced.1
          (@Continuous.comp ℝ ℝ ℝ usual usual (gamA s α) (fun x => c * x) id
            (continuous_id_iff_le.2 (usual_le_gamA s α)) (usual_mul c))
      have hb : TopologicalSpace.induced (fun x : ℝ => c * x) (gamA s α) ≤ bohrTop := by
        have h2 : @Continuous ℝ (ℝ → T) (gamA s α) _ E := by
          have h3 := gamA_le_bohr s α
          rw [bohr_eq] at h3
          exact continuous_iff_le_induced.2 h3
        have h4 : Continuous (fun g : ℝ → T => fun y => g (y / c)) :=
          continuous_pi fun y => continuous_apply (y / c)
        have h5 : (E : ℝ → ℝ → T)
            = (fun g : ℝ → T => fun y => g (y / c)) ∘ E ∘ (fun x => c * x) := by
          funext x y
          show ((x * y : ℝ) : T) = (((c * x) * (y / c) : ℝ) : T)
          congr 1
          field_simp
        rw [bohr_eq]
        refine continuous_iff_le_induced.1 ?_
        have h6 := @Continuous.comp ℝ (ℝ → T) (ℝ → T)
          (TopologicalSpace.induced (fun x : ℝ => c * x) (gamA s α)) _ _ _ _ h4
          (@Continuous.comp ℝ ℝ (ℝ → T)
            (TopologicalSpace.induced (fun x : ℝ => c * x) (gamA s α)) (gamA s α) _ _ _ h2
            continuous_induced_dom)
        rwa [← h5] at h6
      have htb : ∀ a ∈ A, Tb (@nhds ℝ (TopologicalSpace.induced (fun x : ℝ => c * x)
          (gamA s α)) 0) (dil a (Sset s)) := by
        intro a ha V hV
        have hn : @nhds ℝ (TopologicalSpace.induced (fun x : ℝ => c * x) (gamA s α)) 0
            = comap (fun x => c * x) (@nhds ℝ (gamA s α) 0) := by
          have h1 := @nhds_induced ℝ ℝ (gamA s α) (fun x => c * x) (0 : ℝ)
          rwa [mul_zero] at h1
        rw [hn] at hV
        obtain ⟨W, hW, hWV⟩ := mem_comap.1 hV
        obtain ⟨F, hF⟩ := (tb_dil_gammaA_iff s α A hpos hmono hq hα hA (c * a)).2 (h a ha) W hW
        refine ⟨F.image fun f => f / c, ?_⟩
        rintro _ ⟨u, hu', rfl⟩
        obtain ⟨f, hfF, hf⟩ := hF _ ⟨u, hu', rfl⟩
        refine ⟨f / c, Finset.mem_image_of_mem _ hfF, hWV ?_⟩
        have h1 : c * (a * u - f / c) = c * a * u - f := by
          field_simp
        show c * (a * u - f / c) ∈ W
        rw [h1]
        exact hf
      exact continuous_iff_le_induced.2
        (gamA_finer s α A hpos hmono hq hα hA _ hg' hu hb htb)

/-- `γ_A` is not a vector group topology. -/
theorem not_all_mul_continuous (A : AddSubgroup ℝ) (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0)) (hα : range α = (A : Set ℝ))
    (hA : A ≠ ⊥) : ∃ c : ℝ, ¬ @Continuous ℝ ℝ (gamA s α) (gamA s α) (fun x => c * x) := by
  obtain ⟨⟨a, ha⟩, ha0'⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.1 hA
  have ha0 : a ≠ 0 := fun h => ha0' (Subtype.ext h)
  obtain ⟨r, hr⟩ := exists_not_mem α A hα
  refine ⟨r / a, fun h => hr ?_⟩
  have h1 := (mul_continuous_iff s α A hpos hmono hq hα hA (r / a)).1 h a ha
  rwa [div_mul_cancel₀ r ha0] at h1

end Serving
end PVGFive
