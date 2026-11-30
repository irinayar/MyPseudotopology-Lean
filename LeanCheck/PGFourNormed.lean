import Mathlib
import LeanCheck.PGFourMixed
import LeanCheck.PGFourPretop

/-!
# PGfour: normed spaces with their bounded sets, two further statements (Lean check)

Scope. `PGfour.tex`, Proposition 5.17(b) and Remark 5.18.

* `balls_gens`, `mixed_base` : Proposition 5.17(b): the sets `Γ(V₁, V₂, …)` with absolutely convex `Vₙ` and the balls
  of radius `2ⁿ` form a base of neighbourhoods of `0` of the finest group topology above `ξ`. That this is the mixed
  topology of Wiweger when the closed unit ball is closed is quoted;
* `weakstar` : Remark 5.18: on the dual of an infinite-dimensional separable Banach space, with the weak* topology
  and the bounded sets, some vicinity set of `0` contains no set which contains `0` and is open for the modification;
  `weakstar_not_nbhd` : so it is a neighbourhood of `0` in no group topology above `ξ`.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology Pointwise

namespace PG
namespace NormedFour

open PG.Mixed

section Base
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The balls of radius `2ⁿ`. -/
def balls (n : ℕ) : Set E := Metric.closedBall (0 : E) (2 ^ n)

theorem balls_gens : Gens (balls E) := by
  refine ⟨fun n => ?_, fun n x hx => ?_, fun n => ?_⟩
  · simp [balls]
  · simpa [balls] using hx
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    simp only [balls, Metric.mem_closedBall, dist_zero_right] at ha hb ⊢
    calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
      _ ≤ 2 ^ n + 2 ^ n := add_le_add ha hb
      _ = 2 ^ (n + 1) := by ring

theorem balls_bdd (n : ℕ) : balls E n ∈ bdd E :=
  ⟨2 ^ n, fun a ha => by simpa [balls] using ha⟩

theorem balls_cofinal (A : Set E) (hA : A ∈ bdd E) : ∃ n, A ⊆ balls E n := by
  obtain ⟨r, hr⟩ := hA
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt r (by norm_num : (1 : ℝ) < 2)
  exact ⟨n, fun a ha => by
    simp only [balls, Metric.mem_closedBall, dist_zero_right]
    exact le_trans (hr a ha) hn.le⟩

/-- Proposition 5.17(b). -/
theorem mixed_base (β : TopologicalSpace E) (hβ : @IsTopologicalAddGroup E β _)
    (hlc : ∀ U ∈ @nhds E β 0, ∃ W ∈ @nhds E β 0, W ⊆ U ∧ Convex ℝ W ∧ Balanced ℝ W) :
    (@nhds E (gammaTop β hβ (balls E) (balls_gens E)) 0).HasBasis
      (fun V : ℕ → Set E => ∀ i, V i ∈ @nhds E β 0 ∧ Convex ℝ (V i) ∧ Balanced ℝ (V i)) (Gam (balls E)) := by
  refine (gamma_nhds_zero β hβ (balls E) (balls_gens E)).to_hasBasis (fun V hV => ?_) (fun V hV => ?_)
  · choose W hW hsub hc hb using fun i => hlc (V i) (hV i)
    exact ⟨W, fun i => ⟨hW i, hc i, hb i⟩, Gam_mono hsub⟩
  · exact ⟨V, fun i => (hV i).1, subset_rfl⟩

end Base

section WeakStar
variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The weak* topology on the dual. -/
@[instance_reducible] noncomputable def wstar : TopologicalSpace (StrongDual ℝ X) :=
  TopologicalSpace.induced (fun f : StrongDual ℝ X => StrongDual.toWeakDual f) inferInstance

theorem wstar_group : @IsTopologicalAddGroup (StrongDual ℝ X) (wstar X) _ :=
  isTopologicalAddGroup_induced (StrongDual.toWeakDual (𝕜 := ℝ) (E := X))

theorem wstar_t2 : @T2Space (StrongDual ℝ X) (wstar X) := by
  letI := wstar X
  exact (Topology.IsEmbedding.mk (Topology.IsInducing.mk rfl)
    (StrongDual.toWeakDual (𝕜 := ℝ) (E := X)).injective).t2Space

theorem wstar_smul (c : ℝ) : @Continuous (StrongDual ℝ X) (StrongDual ℝ X) (wstar X) (wstar X)
    fun f => c • f := by
  letI := wstar X
  refine continuous_induced_rng.2 ?_
  have h : Continuous fun f : StrongDual ℝ X => StrongDual.toWeakDual f := continuous_induced_dom
  have he : ((fun f : StrongDual ℝ X => StrongDual.toWeakDual f) ∘ fun f => c • f)
      = fun f : StrongDual ℝ X => c • StrongDual.toWeakDual f := by
    funext f
    exact map_smul _ _ _
  rw [he]
  exact h.const_smul c

theorem norm_le_wstar : PG.Mixed.normTop (StrongDual ℝ X) ≤ wstar X :=
  continuous_iff_le_induced.1 NormedSpace.Dual.toWeakDual_continuous

/-- Every subset of the dual of a separable space has a countable subset which is weak* dense in it. -/
theorem wstar_tight [TopologicalSpace.SeparableSpace X] (B : Set (StrongDual ℝ X))
    (h0 : (0 : StrongDual ℝ X) ∈ @closure _ (wstar X) B) :
    ∃ C ⊆ B, C.Countable ∧ (0 : StrongDual ℝ X) ∈ @closure _ (wstar X) C := by
  letI := wstar X
  let ball : ℕ → Set (StrongDual ℝ X) := fun n => Metric.closedBall 0 n
  have sep : ∀ n, ∃ C ⊆ B ∩ ball n, C.Countable ∧ B ∩ ball n ⊆ closure C := by
    intro n
    set K : Set (WeakDual ℝ X) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) n with hK
    have hKc : IsCompact K := WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := X) 0 n
    haveI : TopologicalSpace.MetrizableSpace K := WeakDual.metrizable_of_isCompact ℝ X K hKc
    haveI : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    letI := TopologicalSpace.metrizableSpaceMetric K
    haveI : SecondCountableTopology K := inferInstance
    let f : (B ∩ ball n : Set (StrongDual ℝ X)) → K := fun g => ⟨StrongDual.toWeakDual g.1, g.2.2⟩
    have hf : Topology.IsInducing f := by
      have h1 : Topology.IsInducing fun g : StrongDual ℝ X => StrongDual.toWeakDual g := Topology.IsInducing.mk rfl
      have h2 : Topology.IsInducing fun g : (B ∩ ball n : Set (StrongDual ℝ X)) => StrongDual.toWeakDual g.1 :=
        h1.comp Topology.IsInducing.subtypeVal
      exact Topology.IsInducing.of_comp (f := f) (g := (Subtype.val : K → WeakDual ℝ X))
        (by fun_prop) continuous_subtype_val h2
    haveI : SecondCountableTopology (B ∩ ball n : Set (StrongDual ℝ X)) := hf.secondCountableTopology
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (B ∩ ball n : Set (StrongDual ℝ X))
    refine ⟨Subtype.val '' D, ?_, hDc.image _, fun g hg => ?_⟩
    · rintro _ ⟨d, _, rfl⟩
      exact d.2
    · exact closure_subtype.1 (hDd ⟨g, hg⟩)
  choose C hCsub hCc hCd using sep
  refine ⟨⋃ n, C n, iUnion_subset fun n => (hCsub n).trans inter_subset_left, countable_iUnion hCc, ?_⟩
  have h1 : B ⊆ closure (⋃ n, C n) := by
    intro g hg
    obtain ⟨n, hn⟩ := exists_nat_ge ‖g‖
    have h2 : g ∈ B ∩ ball n := ⟨hg, by simpa [ball] using hn⟩
    exact closure_mono (subset_iUnion C n) (hCd n h2)
  exact closure_minimal h1 isClosed_closure h0

/-- The weak* topology of an infinite-dimensional space is not the norm topology. -/
theorem wstar_ne_norm (hdim : ¬ FiniteDimensional ℝ X) : wstar X ≠ PG.Mixed.normTop (StrongDual ℝ X) := by
  intro h
  have hball : Metric.ball (0 : StrongDual ℝ X) 1 ∈ @nhds _ (wstar X) 0 := by
    rw [h]
    exact Metric.ball_mem_nhds _ one_pos
  rw [show @nhds _ (wstar X) (0 : StrongDual ℝ X) = Filter.comap (fun f => StrongDual.toWeakDual f)
    (𝓝 (StrongDual.toWeakDual 0)) from nhds_induced _ _, Filter.mem_comap] at hball
  obtain ⟨U, hU, hsub⟩ := hball
  have hemb : Topology.IsInducing fun (g : WeakDual ℝ X) (x : X) => g x := Topology.IsInducing.mk rfl
  rw [hemb.nhds_eq_comap, Filter.mem_comap] at hU
  obtain ⟨t, ht, htU⟩ := hU
  rw [nhds_pi, Filter.mem_pi] at ht
  obtain ⟨F, hF, v, hv, hvt⟩ := ht
  have key : ∀ f : StrongDual ℝ X, (∀ x ∈ F, f x = 0) → f = 0 := by
    intro f hf
    have all : ∀ c : ℝ, ‖c • f‖ < 1 := by
      intro c
      have h1 : StrongDual.toWeakDual (c • f) ∈ U := by
        refine htU (hvt fun x hx => ?_)
        have h2 : (c • f) x = 0 := by simp [hf x hx]
        have h3 := mem_of_mem_nhds (hv x)
        have h4 : (StrongDual.toWeakDual (0 : StrongDual ℝ X)) x = 0 := rfl
        rw [h4] at h3
        show (c • f) x ∈ v x
        rwa [h2]
      exact mem_ball_zero_iff.1 (hsub h1)
    by_contra hf0
    have hpos : 0 < ‖f‖ := norm_pos_iff.2 hf0
    have h1 := all (2 / ‖f‖)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne'] at h1
    norm_num at h1
  haveI : Finite F := hF.to_subtype
  let L : StrongDual ℝ X →ₗ[ℝ] (F → ℝ) :=
    { toFun := fun f x => f x.1
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    exact key f fun x hx => congrFun hf ⟨x, hx⟩
  haveI : FiniteDimensional ℝ (StrongDual ℝ X) := FiniteDimensional.of_injective L hL
  apply hdim
  exact FiniteDimensional.of_injective (NormedSpace.inclusionInDoubleDual ℝ X).toLinearMap
    (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).injective

/-- Remark 5.18. -/
theorem weakstar [TopologicalSpace.SeparableSpace X] (hdim : ¬ FiniteDimensional ℝ X) :
    ∃ S ∈ @Vxi (StrongDual ℝ X) (wstar X) (bdd (StrongDual ℝ X)) 0,
      ¬ ∃ O : Set (StrongDual ℝ X), @IsOpenXi _ (wstar X) (bdd (StrongDual ℝ X)) O ∧
        (0 : StrongDual ℝ X) ∈ O ∧ O ⊆ S := by
  have hnt : Nontrivial (StrongDual ℝ X) := by
    rcases subsingleton_or_nontrivial X with h | h
    · exact absurd (inferInstance : FiniteDimensional ℝ X) hdim
    · infer_instance
  have hg := wstar_group X
  have ht2 := wstar_t2 X
  have hadm : AdmIdeal (bdd (StrongDual ℝ X)) := bdd_adm
  have hnp : ¬ @xi _ (wstar X) (bdd (StrongDual ℝ X))
      (@Vxi _ (wstar X) (bdd (StrongDual ℝ X)) 0) 0 := by
    intro hxi
    obtain ⟨_, hle, A, ⟨r, hr⟩, hA⟩ := hxi
    have hbounded : ∀ s : ℝ, ∃ V ∈ @nhds _ (wstar X) (0 : StrongDual ℝ X),
        ∀ f ∈ V, ‖f‖ ≤ s → ‖f‖ ≤ r := by
      intro s
      have hsmem : Metric.closedBall (0 : StrongDual ℝ X) s ∈ bdd (StrongDual ℝ X) :=
        ⟨s, fun a ha => by simpa using ha⟩
      have hconv : @xi _ (wstar X) (bdd (StrongDual ℝ X))
          (@nhds _ (wstar X) 0 ⊓ 𝓟 (Metric.closedBall (0 : StrongDual ℝ X) s)) 0 ∨ s < 0 := by
        rcases lt_or_ge s 0 with hs | hs
        · exact Or.inr hs
        · refine Or.inl ⟨?_, inf_le_left, _, hsmem, Filter.mem_inf_of_right (Filter.mem_principal_self _)⟩
          letI := wstar X
          refine Filter.inf_principal_neBot_iff.2 fun U hU => ⟨0, mem_of_mem_nhds hU, ?_⟩
          simpa using hs
      rcases hconv with hconv | hs
      · have h1 : A ∈ @nhds _ (wstar X) 0 ⊓ 𝓟 (Metric.closedBall (0 : StrongDual ℝ X) s) :=
          (show _ ≤ @Vxi _ (wstar X) (bdd (StrongDual ℝ X)) 0 from le_sSup hconv) hA
        obtain ⟨V, hV, hVA⟩ := Filter.mem_inf_principal'.1 h1 |> fun h => (⟨_, h, rfl⟩ :
          ∃ V ∈ @nhds _ (wstar X) (0 : StrongDual ℝ X),
            V = (Metric.closedBall (0 : StrongDual ℝ X) s)ᶜ ∪ A)
        refine ⟨V, hV, fun f hf hfs => hr f ?_⟩
        rw [hVA] at hf
        rcases hf with hf | hf
        · exact absurd (by simpa using hfs) hf
        · exact hf
      · exact ⟨univ, Filter.univ_mem, fun f _ hfs => absurd (le_trans (norm_nonneg f) hfs) (not_le.2 hs)⟩
    have h1 := (norm_pretop_iff (wstar X) (wstar_smul X)).1 ⟨r, hbounded⟩
    have h2 : wstar X = PG.Mixed.normTop (StrongDual ℝ X) := by
      have hsm : @ContinuousSMul ℝ (StrongDual ℝ X) _ _ (wstar X) := by
        letI := wstar X
        refine ⟨continuous_induced_rng.2 ?_⟩
        have h : Continuous fun f : StrongDual ℝ X => StrongDual.toWeakDual f := continuous_induced_dom
        have he : ((fun f : StrongDual ℝ X => StrongDual.toWeakDual f) ∘ fun p : ℝ × StrongDual ℝ X => p.1 • p.2)
            = fun p : ℝ × StrongDual ℝ X => p.1 • StrongDual.toWeakDual p.2 := by
          funext p
          exact map_smul _ _ _
        rw [he]
        exact continuous_fst.smul (h.comp continuous_snd)
      exact eq_normTop (wstar X) hg hsm (norm_le_wstar X) h1
    exact wstar_ne_norm X hdim h2
  have cof : ∀ B ∈ bdd (StrongDual ℝ X), ∃ n, B ⊆ balls (StrongDual ℝ X) n :=
    fun B hB => balls_cofinal _ B hB
  have iff := @PG.pretopological_iff_open_base (StrongDual ℝ X) _ (wstar X) hg ht2 _ hadm
    (balls (StrongDual ℝ X)) (balls_bdd _) (balls_gens _).mono cof (wstar_tight X)
  by_contra hno
  refine hnp (iff.2 fun S hS => ?_)
  by_contra h
  exact hno ⟨S, hS, h⟩

/-- So the set `S` of Remark 5.18 is a neighbourhood of `0` in no group topology above `ξ`. -/
theorem weakstar_not_nbhd (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace.SeparableSpace X]
    (hdim : ¬ FiniteDimensional ℝ X) :
    ∃ S ∈ @Vxi (StrongDual ℝ X) (wstar X) (bdd (StrongDual ℝ X)) 0,
      ∀ σ : TopologicalSpace (StrongDual ℝ X),
        (∀ (F : Filter (StrongDual ℝ X)) (x : StrongDual ℝ X),
          @xi _ (wstar X) (bdd (StrongDual ℝ X)) F x → F ≤ @nhds _ σ x) →
        S ∉ @nhds _ σ 0 := by
  obtain ⟨S, hS, hno⟩ := weakstar X hdim
  refine ⟨S, hS, fun σ hσ h => ?_⟩
  obtain ⟨O, hOS, hO, h0⟩ := (@mem_nhds_iff _ σ 0 S).1 h
  refine hno ⟨O, fun x hx F hF => ?_, h0, hOS⟩
  exact hσ F x hF (@IsOpen.mem_nhds _ σ x O hO hx)

end WeakStar

end NormedFour
end PG
