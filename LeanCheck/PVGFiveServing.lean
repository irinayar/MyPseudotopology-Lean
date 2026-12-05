import Mathlib
import LeanCheck.PVGFiveFinest
import LeanCheck.PVGFourRigid
import LeanCheck.PVGFourCharacterized
import LeanCheck.PVGTwoCountable

/-!
# Serving, the finest topology, and its consequences, for sparse sequences (Lean check)

`s n > 0`, monotone, with `s n / s (n+1) → 0`. `S = Sset s`. `γ_δ` is `PVG.Two.gamTop δ`, the Bohr
topology is `PVG.Q95.bohrTop`, `γ_A` is `gamA s α`, where `α` enumerates the countable subgroup `A`.
In Mathlib's order `t₁ ≤ t₂` means that `t₁` is finer.

* `tb_gam_iff`, `tb_dil_gam_iff`: total boundedness for `γ_δ`; `usual_le_gam`, `gam_ne_bohr'`.
* `dense_eHom`: `e ℝ` is dense in `G_A`.
* `gammaA_trace`, `gammaA_ne_bohr`, `finest_serving`, `tb_dil_gammaA_iff`.
* `trace_iff_tb`.
* `gammaA_lqc`, `gammaA_eq_iInf`, `gammaA_ne_countable`.
* `rigid_iff`.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

namespace PVGFive
namespace Serving

open Filter Topology Set
open PVG.Q95 (bohrTop)
open PVG.Two (gamTop InA bset)
open PVG.Lac (dint)
open PVGFour.Duality (E Sset KS Coh incl comb dom V)
open PVGFive.Finest (eC)

/-- The circle. -/
abbrev T : Type := AddCircle (1 : ℝ)

set_option warn.classDefReducibility false
set_option linter.style.haveILetI false

/-- The usual topology of the line. -/
abbrev usual : TopologicalSpace ℝ := inferInstance

/-- `Y` is totally bounded for the neighbourhood filter `N` of `0`. -/
def Tb (N : Filter ℝ) (Y : Set ℝ) : Prop := ∀ V ∈ N, ∃ F : Finset ℝ, ∀ y ∈ Y, ∃ f ∈ F, y - f ∈ V

/-- The dilate `a Y`. -/
def dil (a : ℝ) (Y : Set ℝ) : Set ℝ := (fun t => a * t) '' Y

/-! ## General facts -/

lemma le_of_nhds0 (t1 t2 : TopologicalSpace ℝ) (h1 : @IsTopologicalAddGroup ℝ t1 _)
    (h2 : @IsTopologicalAddGroup ℝ t2 _) (h : @nhds ℝ t1 0 ≤ @nhds ℝ t2 0) : t1 ≤ t2 := by
  refine le_of_nhds_le_nhds fun x => ?_
  intro W hW
  rw [PVG.Two.mem_nhds_translate t2 h2] at hW
  rw [PVG.Two.mem_nhds_translate t1 h1]
  exact h hW

lemma dint_coe (u : ℝ) : ‖(u : T)‖ = dint u := rfl

lemma bohr_eq : bohrTop = TopologicalSpace.induced (E : ℝ → ℝ → T) inferInstance := by
  have h : (E : ℝ → ℝ → T) = (fun κ : PVG.Q95.K => (κ : ℝ → T)) ∘ PVG.Q95.e := by
    funext x y
    show ((x * y : ℝ) : T) = ((y * x : ℝ) : T)
    rw [mul_comm]
  rw [h, ← induced_compose]
  rfl

lemma bohr_group : @IsTopologicalAddGroup ℝ bohrTop _ := PVG.Q95.bohr_isTopologicalAddGroup

lemma usual_le_bohr : usual ≤ bohrTop := continuous_iff_le_induced.1 PVG.Q95.continuous_e

lemma bohr_t2 : @T2Space ℝ bohrTop := PVG.Q95.bohr_t2

/-- A set of points whose pieces are in `bset` has a finite set of representatives. -/
lemma reps (Y : Set ℝ) (F : Finset ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ R : Finset ℝ, ↑R ⊆ Y ∧ ∀ y ∈ Y, ∃ f ∈ R, y - f ∈ bset F η := by
  classical
  obtain ⟨X, hX⟩ := PVG.Two.bohr_tb F (half_pos hη)
  let P : ℝ → ℝ → Prop := fun x0 f => f ∈ Y ∧ f - x0 ∈ bset F (η / 2)
  let X' := X.filter fun x0 => ∃ f, P x0 f
  have hX' : ∀ x0 ∈ X', ∃ f, P x0 f := fun x0 h => (Finset.mem_filter.1 h).2
  choose g hg using hX'
  refine ⟨X'.attach.image fun x => g x.1 x.2, ?_, fun y hy => ?_⟩
  · intro f hf
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hf
    exact (hg x.1 x.2).1
  · obtain ⟨x0, hx0, h⟩ := hX y
    have hx0' : x0 ∈ X' := Finset.mem_filter.2 ⟨hx0, y, hy, h⟩
    refine ⟨g x0 hx0', Finset.mem_image.2 ⟨⟨x0, hx0'⟩, Finset.mem_attach _ _, rfl⟩, fun b hb => ?_⟩
    have h1 : dint (b * (y - x0)) < η / 2 := h b hb
    have h2 : dint (b * (g x0 hx0' - x0)) < η / 2 := (hg x0 hx0').2 b hb
    have h3 : b * (y - g x0 hx0') = b * (y - x0) - b * (g x0 hx0' - x0) := by ring
    rw [h3]
    exact lt_of_le_of_lt (PVG.Two.dint_sub_le _ _) (by linarith)

/-! ## The topologies `γ_δ` -/

lemma usual_le_gam (δ : ℕ → ℝ) (h0 : Tendsto δ atTop (𝓝 0)) : usual ≤ gamTop δ := by
  obtain ⟨M, hM⟩ := h0.abs.bddAbove_range
  exact le_of_nhds_le_nhds fun x => PVG.Two.gam_coarser_euclid δ M (fun k => hM ⟨k, rfl⟩) x

lemma gam_ne_bohr' (δ : ℕ → ℝ) (h0 : Tendsto δ atTop (𝓝 0)) (hne : ∃ᶠ k in atTop, δ k ≠ 0) :
    gamTop δ ≠ bohrTop := by
  refine PVG.Two.gam_ne_bohr δ fun hfin => ?_
  have hR : (range δ \ {0}).Finite := hfin.sdiff
  have h1 : (range δ \ {0})ᶜ ∈ 𝓝 (0 : ℝ) :=
    hR.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨k, hk, hk'⟩ := (hne.and_eventually (h0.eventually h1)).exists
  exact hk' ⟨mem_range_self k, hk⟩

/-- A set is totally bounded for `γ_δ` exactly when its tails are uniformly small. -/
theorem tb_gam_iff (δ : ℕ → ℝ) (h0 : Tendsto δ atTop (𝓝 0)) (X : Set ℝ) :
    Tb (@nhds ℝ (gamTop δ) 0) X ↔
      ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ x ∈ X, dint (δ k * x) ≤ ε := by
  classical
  constructor
  · intro h ε hε
    have hV : {x : ℝ | ∀ k, dint (δ k * x) ≤ ε / 2} ∈ @nhds ℝ (gamTop δ) 0 :=
      (PVG.Two.mem_nhds_gam δ _).2 ⟨univ, Filter.univ_mem, ε / 2, half_pos hε, fun x _ hx => hx⟩
    obtain ⟨F, hF⟩ := h _ hV
    have h1 : ∀ᶠ k in atTop, ∀ f ∈ F, dint (δ k * f) ≤ ε / 2 := by
      refine (eventually_all_finset F).2 fun f _ => ?_
      have h2 : Tendsto (fun k => |δ k * f|) atTop (𝓝 0) := by
        simpa using (h0.mul_const f).abs
      filter_upwards [h2.eventually_le_const (half_pos hε)] with k hk
      exact (PVG.Lac.dint_le_abs _).trans hk
    filter_upwards [h1] with k hk x hx
    obtain ⟨f, hfF, hf⟩ := hF x hx
    have h3 : δ k * x = δ k * (x - f) + δ k * f := by ring
    rw [h3]
    have h4 : dint (δ k * (x - f)) ≤ ε / 2 := hf k
    exact (PVG.Lac.dint_add_le _ _).trans (by linarith [hk f hfF])
  · intro h W hW
    obtain ⟨B, hB, η, hη, hBW⟩ := (PVG.Two.mem_nhds_gam δ W).1 hW
    obtain ⟨F0, η', hη', hF0⟩ := PVG.Two.exists_bset_subset hB
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h (η / 2) (half_pos hη))
    let Ψ : ℝ → (F0 → T) × (Fin N → T) := fun x =>
      (fun b => ((b.1 * x : ℝ) : T), fun k => ((δ k.1 * x : ℝ) : T))
    have htb : TotallyBounded (Ψ '' X) := isCompact_univ.totallyBounded.subset (subset_univ _)
    have hρ : 0 < min η' η := lt_min hη' hη
    obtain ⟨t, htsub, htfin, htcov⟩ := Metric.finite_approx_of_totallyBounded htb _ hρ
    obtain ⟨u, huX, hufin, hu⟩ :=
      (Set.exists_subset_image_finite_and (f := Ψ) (s := X) (p := fun v => v = t)).1
        ⟨t, htsub, htfin, rfl⟩
    refine ⟨hufin.toFinset, fun x hx => ?_⟩
    have hx' := htcov (mem_image_of_mem Ψ hx)
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.1 hx'
    rw [← hu] at hyt
    obtain ⟨f, hfu, rfl⟩ := hyt
    refine ⟨f, hufin.mem_toFinset.2 hfu, ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hxy
    obtain ⟨hxy1, hxy2⟩ := hxy
    rw [dist_pi_lt_iff hρ] at hxy1 hxy2
    have hd : ∀ a b : ℝ, dist (a : T) (b : T) = dint (a - b) := fun a b => by
      rw [dist_eq_norm, ← AddCircle.coe_sub]
      rfl
    refine hBW _ (hF0 fun b hb => ?_) fun k => ?_
    · have h1 : dist ((b * x : ℝ) : T) ((b * f : ℝ) : T) < min η' η := hxy1 ⟨b, hb⟩
      rw [hd, ← mul_sub] at h1
      exact h1.trans_le (min_le_left _ _)
    · rcases lt_or_ge k N with hk | hk
      · have h1 : dist ((δ k * x : ℝ) : T) ((δ k * f : ℝ) : T) < min η' η := hxy2 ⟨k, hk⟩
        rw [hd, ← mul_sub] at h1
        exact (h1.trans_le (min_le_right _ _)).le
      · have h1 := hN k hk x hx
        have h2 := hN k hk f (huX hfu)
        rw [mul_sub]
        exact (PVG.Two.dint_sub_le _ _).trans (by linarith)

/-- `a S` is totally bounded for `γ_δ` exactly when `a ∈ A(δ)`. -/
theorem tb_dil_gam_iff (s δ : ℕ → ℝ) (h0 : Tendsto δ atTop (𝓝 0)) (a : ℝ) :
    Tb (@nhds ℝ (gamTop δ) 0) (dil a (Sset s)) ↔ InA δ s a := by
  rw [tb_gam_iff δ h0]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with k hk n
    have h1 : dint (δ k * (a * s n)) ≤ ε :=
      hk _ ⟨s n, mem_insert_of_mem _ (Or.inl ⟨n, rfl⟩), rfl⟩
    have h2 : a * δ k * s n = δ k * (a * s n) := by ring
    rwa [h2]
  · intro h ε hε
    filter_upwards [h ε hε] with k hk x hx
    obtain ⟨u, hu, rfl⟩ := hx
    rcases hu with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
    · simp only [mul_zero, PVG.Two.dint_zero]
      exact hε.le
    · have h2 : δ k * (a * s n) = a * δ k * s n := by ring
      show dint (δ k * (a * s n)) ≤ ε
      rw [h2]
      exact hk n
    · have h2 : δ k * (a * -s n) = -(a * δ k * s n) := by ring
      show dint (δ k * (a * -s n)) ≤ ε
      rw [h2, PVG.Lac.dint_neg]
      exact hk n

/-! ## The topology `γ_A` -/

variable (s α : ℕ → ℝ)

/-- `γ_A`: the topology that `x ↦ e x` induces on the line from `G_A`. -/
def gamA : TopologicalSpace ℝ := TopologicalSpace.induced (PVGFive.Finest.eHom s α) inferInstance

lemma nhds_gamA : @nhds ℝ (gamA s α) 0 = comap (PVGFive.Finest.eHom s α) (𝓝 0) := by
  have h := @nhds_induced _ _ (inferInstance : TopologicalSpace (Coh s α))
    (PVGFive.Finest.eHom s α) (0 : ℝ)
  rwa [map_zero] at h

lemma usual_le_gamA : usual ≤ gamA s α :=
  continuous_iff_le_induced.1 (PVGFive.Finest.continuous_eHom s α)

lemma gamA_le_bohr : gamA s α ≤ bohrTop := by
  rw [bohr_eq]
  have h : @Continuous ℝ (ℝ → T) (gamA s α) _ E := by
    have h1 : @Continuous ℝ (Coh s α) (gamA s α) _ (PVGFive.Finest.eHom s α) :=
      continuous_induced_dom
    have h2 : Continuous (fun g : Coh s α => g.val) :=
      continuous_pi fun y => PVGFour.Duality.continuous_eval y
    exact @Continuous.comp ℝ (Coh s α) (ℝ → T) (gamA s α) _ _ _ _ h2 h1
  exact continuous_iff_le_induced.1 h

lemma coh_group (A : AddSubgroup ℝ) (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0)) (hα : range α = (A : Set ℝ))
    (hA : A ≠ ⊥) : IsTopologicalAddGroup (Coh s α) :=
  (PVGFive.Finest.gammaA_admissible s α A hpos hmono hq hα hA).1

lemma gamA_group (A : AddSubgroup ℝ) (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0)) (hα : range α = (A : Set ℝ))
    (hA : A ≠ ⊥) : @IsTopologicalAddGroup ℝ (gamA s α) _ := by
  have := coh_group s α A hpos hmono hq hα hA
  exact isTopologicalAddGroup_induced (PVGFive.Finest.eHom s α)

/-- Every group topology between the usual and the Bohr one for which the sets `a S`, `a ∈ A`, are
totally bounded is coarser than `γ_A`. -/
theorem gamA_finer (A : AddSubgroup ℝ) (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0)) (hα : range α = (A : Set ℝ))
    (hA : A ≠ ⊥) (γ : TopologicalSpace ℝ) (hg : @IsTopologicalAddGroup ℝ γ _) (hu : usual ≤ γ)
    (hb : γ ≤ bohrTop) (htb : ∀ a ∈ A, Tb (@nhds ℝ γ 0) (dil a (Sset s))) : gamA s α ≤ γ := by
  refine le_of_nhds0 _ _ (gamA_group s α A hpos hmono hq hα hA) hg ?_
  intro O hO
  have hj : @Continuous ℝ ℝ usual γ (AddMonoidHom.id ℝ) := continuous_id_iff_le.2 hu
  have hB : ∀ y : ℝ, ∃ χ : ℝ →+ T, @Continuous ℝ T γ PVG.Two.circleTop χ ∧
      ∀ x, χ (AddMonoidHom.id ℝ x) = ((x * y : ℝ) : T) := by
    intro y
    refine ⟨PVG.Q95.e y, ?_, fun x => rfl⟩
    have h1 : @Continuous ℝ T bohrTop PVG.Two.circleTop (PVG.Q95.e y) := by
      have h2 : (PVG.Q95.e y : ℝ → T) = (fun κ : PVG.Q95.K => κ y) ∘ PVG.Q95.e := by
        funext z
        show ((z * y : ℝ) : T) = ((y * z : ℝ) : T)
        rw [mul_comm]
      rw [h2]
      exact @Continuous.comp ℝ PVG.Q95.K T bohrTop _ PVG.Two.circleTop PVG.Q95.e
        (fun κ : PVG.Q95.K => κ y) (PVG.Q95.continuous_eval y) continuous_induced_dom
    exact continuous_le_dom hb h1
  have hmem : ∀ i, α i ∈ A := fun i => by
    show α i ∈ (A : Set ℝ)
    rw [← hα]
    exact mem_range_self i
  have key := @PVGFive.Finest.coarser_than_gammaA s α ℝ _ γ hg A hpos hq hα (AddMonoidHom.id ℝ)
    hj hB (fun i U hU => by
      obtain ⟨F, hF⟩ := htb (α i) (hmem i) U hU
      exact ⟨F, fun v hv => hF _ ⟨v, hv, rfl⟩⟩)
  obtain ⟨V, hV, h⟩ := key O hO
  rw [nhds_gamA]
  exact ⟨V, hV, fun x hx => h x hx⟩

/-! ## The density of the line in `G_A` -/

theorem dense_eHom : DenseRange (PVGFive.Finest.eHom s α) := by
  intro g
  obtain ⟨m, hm⟩ := PVGFour.Duality.exists_mem_C g
  let Y : Set (PVGFour.Duality.C s α m) := {f | ∃ x : ℝ, f.1 = E x}
  have h1 : (⟨g.val, hm⟩ : PVGFour.Duality.C s α m) ∈ closure Y := by
    rw [closure_subtype]
    let D' : Set (ℝ × (ℕ → ℕ → ℝ → T)) :=
      Icc (-(m : ℝ)) m ×ˢ univ.pi (fun _ => univ.pi (fun _ => E '' Sset s))
    have hD : dom s m ⊆ closure D' := by
      unfold PVGFour.Duality.dom D' PVGFour.Duality.KS
      rw [closure_prod_eq, closure_pi_set]
      simp only [closure_pi_set]
      exact prod_mono subset_closure Subset.rfl
    have hcomb : comb α m '' closure D' ⊆ closure (comb α m '' D') :=
      image_closure_subset_closure_image (PVGFour.Duality.continuous_comb α m)
    have hsub : comb α m '' D' ⊆ Subtype.val '' Y := by
      rintro _ ⟨p, hp, rfl⟩
      have hpd : p ∈ dom s m :=
        ⟨hp.1, fun j hj i hi => subset_closure (hp.2 j hj i hi)⟩
      have hu : ∀ j i : ℕ, ∃ u : ℝ, p.2 j i = E u := by
        intro j i
        obtain ⟨u, -, hu⟩ := hp.2 j (mem_univ _) i (mem_univ _)
        exact ⟨u, hu.symm⟩
      choose u hu using hu
      have hc : comb α m p
          = E (p.1 + ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range m, α i * u j i) := by
        funext y
        have hsum : ∀ f : ℕ → ℝ, (∑ i ∈ Finset.range m, ((f i : ℝ) : T))
            = ((∑ i ∈ Finset.range m, f i : ℝ) : T) := fun f =>
          (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) f _).symm
        unfold PVGFour.Duality.comb
        simp only [hu]
        show ((p.1 * y : ℝ) : T)
            + ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range m, ((u j i * (α i * y) : ℝ) : T)
          = (((p.1 + ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range m, α i * u j i) * y : ℝ) : T)
        rw [add_mul, AddCircle.coe_add, Finset.sum_mul]
        congr 1
        simp only [hsum, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        ring
      refine ⟨⟨comb α m p, ⟨p, hpd, rfl⟩⟩, ⟨_, hc⟩, rfl⟩
    have hg : g.val ∈ comb α m '' dom s m := hm
    exact closure_mono hsub (hcomb (image_mono hD hg))
  have h2 : incl s α m ⟨g.val, hm⟩ = g := PVGFour.Duality.val_injective rfl
  have h3 : incl s α m '' Y ⊆ range (PVGFive.Finest.eHom s α) := by
    rintro _ ⟨f, ⟨x, hx⟩, rfl⟩
    exact ⟨x, PVGFour.Duality.val_injective hx.symm⟩
  have h4 : incl s α m ⟨g.val, hm⟩ ∈ closure (incl s α m '' Y) :=
    image_closure_subset_closure_image (PVGFour.Duality.continuous_incl m) (mem_image_of_mem _ h1)
  rw [h2] at h4
  exact closure_mono h3 h4

/-! ## The traces -/

/-- `J_a = [-1,1] + a S - a S`. -/
def Jset (a : ℝ) : Set ℝ :=
  {x | ∃ t : ℝ, |t| ≤ 1 ∧ ∃ u ∈ Sset s, ∃ v ∈ Sset s, x = t + a * u + (-a) * v}

/-- `γ` induces the Bohr topology on `J_a`. -/
def Trace (γ : TopologicalSpace ℝ) (a : ℝ) : Prop :=
  TopologicalSpace.induced (Subtype.val : Jset s a → ℝ) γ
    = TopologicalSpace.induced (Subtype.val : Jset s a → ℝ) bohrTop

lemma zero_mem_Sset' : (0 : ℝ) ∈ Sset s := mem_insert _ _

lemma zero_mem_Jset (a : ℝ) : (0 : ℝ) ∈ Jset s a :=
  ⟨0, by simp, 0, zero_mem_Sset' s, 0, zero_mem_Sset' s, by ring⟩

/-- A topology between the usual and the Bohr one that induces the Bohr topology on `J_a` makes `a S`
totally bounded. -/
lemma tb_of_trace (γ : TopologicalSpace ℝ) (a : ℝ) (htr : Trace s γ a) :
    Tb (@nhds ℝ γ 0) (dil a (Sset s)) := by
  intro W hW
  let z : Jset s a := ⟨0, zero_mem_Jset s a⟩
  have h1 : (Subtype.val : Jset s a → ℝ) ⁻¹' W
      ∈ @nhds (Jset s a) (TopologicalSpace.induced Subtype.val γ) z := by
    rw [@nhds_induced _ _ γ]
    exact preimage_mem_comap hW
  rw [htr, @nhds_induced _ _ bohrTop] at h1
  obtain ⟨B, hB, hBW⟩ := mem_comap.1 h1
  obtain ⟨F, η, hη, hF⟩ := PVG.Two.exists_bset_subset hB
  obtain ⟨R, hR, hcov⟩ := reps (dil a (Sset s)) F hη
  refine ⟨R, fun y hy => ?_⟩
  obtain ⟨f, hfR, hf⟩ := hcov y hy
  refine ⟨f, hfR, ?_⟩
  have hJ : y - f ∈ Jset s a := by
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨v, hv, rfl⟩ := hR hfR
    exact ⟨0, by simp, u, hu, v, hv, by ring⟩
  exact hBW (a := ⟨y - f, hJ⟩) (hF hf)

lemma exists_C (A : AddSubgroup ℝ) (hα : range α = (A : Set ℝ)) (a : ℝ) (ha : a ∈ A) :
    ∃ m, ∀ x ∈ Jset s a, E x ∈ PVGFour.Duality.C s α m := by
  have h1 : a ∈ range α := by rw [hα]; exact ha
  have h2 : -a ∈ range α := by rw [hα]; exact A.neg_mem ha
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  have hterm : ∀ (k : ℕ) (u : ℝ), u ∈ Sset s → E (α k * u) ∈ PVGFour.Duality.C s α (k + 1) := by
    intro k u hu
    have h := PVGFour.Duality.term_mem_C s α k (h := E u)
      (subset_closure (mem_image_of_mem _ hu))
    have e1 : (fun y => E u (α k * y)) = E (α k * u) := by
      funext y
      show ((u * (α k * y) : ℝ) : T) = ((α k * u * y : ℝ) : T)
      congr 1
      ring
    rwa [e1] at h
  refine ⟨1 + (i + 1) + (j + 1), ?_⟩
  rintro x ⟨t, ht, u, hu, v, hv, rfl⟩
  rw [PVGFour.Duality.E_add, PVGFour.Duality.E_add, ← hj, ← hi]
  exact PVGFour.Duality.add_mem_C s α
    (PVGFour.Duality.add_mem_C s α (PVGFour.Duality.E_mem_C s α (by simpa using ht)) (hterm i u hu))
    (hterm j v hv)

/-- `γ_A` induces the Bohr topology on `J_a` for `a ∈ A`. -/
theorem gammaA_trace (A : AddSubgroup ℝ) (hα : range α = (A : Set ℝ)) (a : ℝ) (ha : a ∈ A) :
    Trace s (gamA s α) a := by
  refine le_antisymm (induced_mono (gamA_le_bohr s α)) ?_
  obtain ⟨m, hm⟩ := exists_C s α A hα a ha
  let tJ : TopologicalSpace (Jset s a) := TopologicalSpace.induced Subtype.val bohrTop
  have hE : @Continuous (Jset s a) (ℝ → T) tJ _ (fun x => E x.1) := by
    have h : tJ = TopologicalSpace.induced (fun x : Jset s a => E x.1) inferInstance := by
      show TopologicalSpace.induced Subtype.val bohrTop = _
      rw [bohr_eq, induced_compose]
      rfl
    rw [h]
    exact continuous_induced_dom
  have hc : @Continuous (Jset s a) (Coh s α) tJ _
      (fun x => PVGFive.Finest.eHom s α x.1) := by
    have h1 : @Continuous (Jset s a) (PVGFour.Duality.C s α m) tJ _
        (fun x => ⟨E x.1, hm x.1 x.2⟩) := @Continuous.subtype_mk _ _ _ tJ _ _ hE _
    have h2 : (fun x : Jset s a => PVGFive.Finest.eHom s α x.1)
        = incl s α m ∘ fun x => ⟨E x.1, hm x.1 x.2⟩ := rfl
    rw [h2]
    exact @Continuous.comp _ _ _ tJ _ _ _ _ (PVGFour.Duality.continuous_incl m) h1
  have h3 : @Continuous (Jset s a) ℝ tJ (gamA s α) Subtype.val :=
    continuous_induced_rng.2 hc
  exact continuous_iff_le_induced.1 h3

/-- `γ_δ` is coarser than `γ_A` when `A ⊆ A(δ)`. -/
lemma gamA_le_gam (A : AddSubgroup ℝ) (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0)) (hα : range α = (A : Set ℝ))
    (hA : A ≠ ⊥) (δ : ℕ → ℝ) (h0 : Tendsto δ atTop (𝓝 0)) (hAδ : ∀ a ∈ A, InA δ s a) :
    gamA s α ≤ gamTop δ :=
  gamA_finer s α A hpos hmono hq hα hA _ (PVG.Two.gam_group δ) (usual_le_gam δ h0)
    (PVG.Two.gam_le_bohr δ) fun a ha => (tb_dil_gam_iff s δ h0 a).2 (hAδ a ha)

/-- For `r ∉ A` there is `δ → 0` without zeros with `A ⊆ A(δ)` and `r ∉ A(δ)`. -/
lemma separate (A : AddSubgroup ℝ) (hpos : ∀ n, 0 < s n)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0)) (hα : range α = (A : Set ℝ))
    (r : ℝ) (hr : r ∉ A) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ (∀ k, δ k ≠ 0) ∧ (∀ a ∈ A, InA δ s a) ∧
      ¬ InA δ s r := by
  have hs0 : ∀ k, s k ≠ 0 := fun k => (hpos k).ne'
  have hs : Tendsto (fun k => |s (k + 1)| / |s k|) atTop atTop := by
    have h : Tendsto (fun k => s k / s (k + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hq, Eventually.of_forall fun k => div_pos (hpos k) (hpos _)⟩
    refine h.inv_tendsto_nhdsGT_zero.congr fun k => ?_
    rw [Pi.inv_apply, inv_div, abs_of_pos (hpos _), abs_of_pos (hpos _)]
  have hc : (A : Set ℝ).Countable := by rw [← hα]; exact countable_range α
  obtain ⟨δ, h0, hne, hin, hout⟩ := PVGFour.Char.characterized s hs0 hs A hc r hr
  refine ⟨δ, h0, hne, fun a ha ε hε => hin a ha ε hε, fun h => ?_⟩
  obtain ⟨k, hk⟩ := (h (1 / 8) (by norm_num)).exists
  obtain ⟨n, hn⟩ := hout k
  have h1 : (1 / 4 : ℝ) ≤ 1 / 8 := le_trans hn (hk n)
  norm_num at h1

lemma exists_not_mem (A : AddSubgroup ℝ) (hα : range α = (A : Set ℝ)) : ∃ r : ℝ, r ∉ A := by
  by_contra h
  refine Cardinal.not_countable_real ((countable_range α).mono fun x _ => ?_)
  rw [hα]
  by_contra hx
  exact h ⟨x, hx⟩

/-- `γ_A` is not the Bohr topology. -/
theorem gammaA_ne_bohr (A : AddSubgroup ℝ) (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0)) (hα : range α = (A : Set ℝ))
    (hA : A ≠ ⊥) : gamA s α ≠ bohrTop := by
  intro h
  obtain ⟨r, hr⟩ := exists_not_mem α A hα
  obtain ⟨δ, h0, hne, hin, -⟩ := separate s α A hpos hq hα r hr
  have h1 : bohrTop ≤ gamTop δ := h ▸ gamA_le_gam s α A hpos hmono hq hα hA δ h0 hin
  exact gam_ne_bohr' δ h0 (Frequently.of_forall hne)
    (le_antisymm (PVG.Two.gam_le_bohr δ) h1)

/-- `γ` serves `A`. -/
def Serves (γ : TopologicalSpace ℝ) (A : Set ℝ) : Prop :=
  @IsTopologicalAddGroup ℝ γ _ ∧ usual ≤ γ ∧ γ ≤ bohrTop ∧ γ ≠ bohrTop ∧ ∀ a ∈ A, Trace s γ a

/-- `γ_A` serves `A`, and it is the finest group topology that does. -/
theorem finest_serving (A : AddSubgroup ℝ) (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0)) (hα : range α = (A : Set ℝ))
    (hA : A ≠ ⊥) :
    Serves s (gamA s α) A ∧ ∀ γ, Serves s γ A → gamA s α ≤ γ := by
  refine ⟨⟨gamA_group s α A hpos hmono hq hα hA, usual_le_gamA s α, gamA_le_bohr s α,
    gammaA_ne_bohr s α A hpos hmono hq hα hA, fun a ha => gammaA_trace s α A hα a ha⟩, ?_⟩
  rintro γ ⟨hg, hu, hb, -, htr⟩
  exact gamA_finer s α A hpos hmono hq hα hA γ hg hu hb fun a ha =>
    tb_of_trace s γ a (htr a ha)

/-- `r S` is totally bounded for `γ_A` exactly when `r ∈ A`. -/
theorem tb_dil_gammaA_iff (A : AddSubgroup ℝ) (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0)) (hα : range α = (A : Set ℝ))
    (hA : A ≠ ⊥) (r : ℝ) :
    Tb (@nhds ℝ (gamA s α) 0) (dil r (Sset s)) ↔ r ∈ A := by
  constructor
  · intro h
    by_contra hr
    obtain ⟨δ, h0, -, hin, hout⟩ := separate s α A hpos hq hα r hr
    have hle := gamA_le_gam s α A hpos hmono hq hα hA δ h0 hin
    exact hout ((tb_dil_gam_iff s δ h0 r).1 fun W hW => h W (nhds_mono hle hW))
  · intro hr
    exact tb_of_trace s _ r (gammaA_trace s α A hα r hr)

/-! ## Facts about the usual topology -/

lemma J0_eq : Jset s 0 = Icc (-1 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨t, ht, u, -, v, -, rfl⟩
    have : t + 0 * u + -0 * v = t := by ring
    rw [this]
    exact abs_le.1 ht
  · intro hx
    exact ⟨x, abs_le.2 hx, 0, zero_mem_Sset' s, 0, zero_mem_Sset' s, by ring⟩

/-- On the compact set `J_0` the usual and the Bohr topology agree. -/
lemma J0_induced :
    TopologicalSpace.induced (Subtype.val : Jset s 0 → ℝ) usual
      = TopologicalSpace.induced (Subtype.val : Jset s 0 → ℝ) bohrTop := by
  refine le_antisymm (induced_mono usual_le_bohr) fun U hU => ?_
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  have hJ : IsCompact (Jset s 0) := by
    rw [J0_eq]
    exact isCompact_Icc
  have hK : IsCompact (Jset s 0 ∩ Vᶜ) := hJ.inter_right hV.isClosed_compl
  have h1 : @IsCompact ℝ bohrTop (Jset s 0 ∩ Vᶜ) := by
    have h := @IsCompact.image ℝ ℝ usual bohrTop _ id hK (continuous_id_iff_le.2 usual_le_bohr)
    rwa [image_id] at h
  have h2 := @IsCompact.isClosed ℝ bohrTop bohr_t2 _ h1
  refine
    ⟨(Jset s 0 ∩ Vᶜ)ᶜ, @IsClosed.isOpen_compl ℝ bohrTop (Jset s 0 ∩ Vᶜ) h2, ?_⟩
  ext x
  simp

/-- A bounded interval is covered by finitely many translates of a neighbourhood of `0`. -/
lemma cover_Icc (M : ℝ) (W : Set ℝ) (hW : W ∈ 𝓝 (0 : ℝ)) :
    ∃ F : Finset ℝ, ∀ x ∈ Icc (-M) M, ∃ f ∈ F, x - f ∈ W := by
  have hnb : ∀ f ∈ Icc (-M) M, {x : ℝ | x - f ∈ W} ∈ 𝓝 f := by
    intro f _
    exact (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hW)
  obtain ⟨F, -, hF⟩ := (isCompact_Icc (a := -M) (b := M)).elim_nhds_subcover _ hnb
  refine ⟨F, fun x hx => ?_⟩
  obtain ⟨f, hfF, hf⟩ := mem_iUnion₂.1 (hF hx)
  exact ⟨f, hfF, hf⟩

/-! ## Serving a single number -/

/-- For a group topology between the usual and the Bohr one, inducing the Bohr topology on `J_a`
is the same as making `a S` totally bounded. -/
theorem trace_iff_tb (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0)) (γ : TopologicalSpace ℝ)
    (hg : @IsTopologicalAddGroup ℝ γ _) (hu : usual ≤ γ) (hb : γ ≤ bohrTop) (a : ℝ) :
    Trace s γ a ↔ Tb (@nhds ℝ γ 0) (dil a (Sset s)) := by
  refine ⟨tb_of_trace s γ a, fun htb => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · refine le_antisymm (induced_mono hb) ?_
    rw [← J0_induced s]
    exact induced_mono hu
  · let A : AddSubgroup ℝ := AddSubgroup.zmultiples a
    let β : ℕ → ℝ := fun n => (Equiv.intEquivNat.symm n) • a
    have hβ : range β = (A : Set ℝ) := by
      ext x
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨Equiv.intEquivNat k, by simp [β]⟩
    have hA : A ≠ ⊥ := fun h => ha (AddSubgroup.zmultiples_eq_bot.1 h)
    have htbA : ∀ c ∈ A, Tb (@nhds ℝ γ 0) (dil c (Sset s)) := by
      rintro c ⟨k, rfl⟩ W hW
      have hW' : (fun x : ℝ => k • x) ⁻¹' W ∈ @nhds ℝ γ 0 := by
        let := γ
        have := hg
        exact (continuous_zsmul k).continuousAt.preimage_mem_nhds (by rwa [smul_zero])
      obtain ⟨F, hF⟩ := htb _ hW'
      refine ⟨F.image fun x => k • x, ?_⟩
      rintro _ ⟨u, hu', rfl⟩
      obtain ⟨f, hfF, hf⟩ := hF _ ⟨u, hu', rfl⟩
      refine ⟨k • f, Finset.mem_image_of_mem _ hfF, ?_⟩
      have h1 : (k • a) * u - k • f = k • (a * u - f) := by
        rw [smul_sub, smul_mul_assoc]
      show (k • a) * u - k • f ∈ W
      rw [h1]
      exact hf
    have hle : gamA s β ≤ γ := gamA_finer s β A hpos hmono hq hβ hA γ hg hu hb htbA
    have htr : Trace s (gamA s β) a :=
      gammaA_trace s β A hβ a (AddSubgroup.mem_zmultiples a)
    refine le_antisymm (induced_mono hb) ?_
    calc TopologicalSpace.induced (Subtype.val : Jset s a → ℝ) bohrTop
        = TopologicalSpace.induced Subtype.val (gamA s β) := htr.symm
      _ ≤ TopologicalSpace.induced Subtype.val γ := induced_mono hle

/-! ## One sequence below every neighbourhood -/

/-- Every neighbourhood of `0` for `γ_A` is one for some `γ_δ` with `A ⊆ A(δ)`. -/
theorem exists_delta (A : AddSubgroup ℝ) (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0)) (hα : range α = (A : Set ℝ))
    (hA : A ≠ ⊥) (O : Set ℝ) (hO : O ∈ @nhds ℝ (gamA s α) 0) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ (∀ a ∈ A, InA δ s a) ∧ O ∈ @nhds ℝ (gamTop δ) 0 := by
  classical
  rw [nhds_gamA] at hO
  obtain ⟨O1, hO1, hO1sub⟩ := mem_comap.1 hO
  obtain ⟨O2, hO2sub, hO2, h02⟩ := mem_nhds_iff.1 hO1
  have hQ := PVGFour.Duality.Q_subset_C A hpos hmono hq hα hA
  have hW : ∀ k, ∃ O' : Set (ℝ → T), IsOpen O' ∧
      (PVGFour.Duality.Coh.val '' O2) ∩ PVGFour.Reflexive.Q (V s α) k
        = O' ∩ PVGFour.Reflexive.Q (V s α) k := by
    intro k
    obtain ⟨m, hm⟩ := hQ k
    obtain ⟨O', hO', hpre⟩ := isOpen_induced_iff.1 (PVGFour.Duality.isOpen_Coh.1 hO2 m)
    refine ⟨O', hO', ?_⟩
    ext f
    refine and_congr_left fun hf => ?_
    have h1 : incl s α m ⟨f, hm hf⟩ ∈ O2 ↔ f ∈ O' := by
      have := Set.ext_iff.1 hpre ⟨f, hm hf⟩
      exact this.symm
    rw [← h1]
    constructor
    · rintro ⟨g, hg, hgf⟩
      have : g = incl s α m ⟨f, hm hf⟩ := PVGFour.Duality.val_injective hgf
      rwa [this] at hg
    · intro h
      exact ⟨_, h, rfl⟩
  obtain ⟨Z, hZ, hZg⟩ := PVGFour.Reflexive.polar_sequence (V s α) (PVGFour.Duality.V_anti s α)
    (PVGFour.Duality.Coh.val '' O2) ⟨0, h02, rfl⟩ hW
  let W : Set ℝ := ⋃ j : ℕ, (Z (j + 1) : Set ℝ)
  have hWc : W.Countable := countable_iUnion fun j => (Z (j + 1)).countable_toSet
  have := hWc.to_subtype
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat W
  let δ : ℕ → ℝ := fun k => if h : ∃ w : W, f w = k then (h.choose : ℝ) else 0
  have hδf : ∀ w : W, δ (f w) = w.1 := by
    intro w
    have h : ∃ w' : W, f w' = f w := ⟨w, rfl⟩
    simp only [δ, dite_eq_left h]
    rw [hf h.choose_spec]
  have hδV : ∀ m, ∀ᶠ k in atTop, δ k ∈ V s α m := by
    intro m
    let bad : Set W := {w | w.1 ∈ (Finset.range m).biUnion fun j => Z (j + 1)}
    have hbad : bad.Finite :=
      (((Finset.range m).biUnion fun j => Z (j + 1)).finite_toSet).preimage
        Subtype.val_injective.injOn
    obtain ⟨N, hN⟩ := (hbad.image f).bddAbove
    refine eventually_atTop.2 ⟨N + 1, fun k hk => ?_⟩
    by_cases h : ∃ w : W, f w = k
    · obtain ⟨w, hw⟩ := h
      rw [← hw, hδf]
      have hnb : w ∉ bad := fun hb => by
        have := hN (mem_image_of_mem f hb)
        omega
      obtain ⟨j, hj⟩ := mem_iUnion.1 w.2
      have hjm : m ≤ j := by
        by_contra hc
        exact hnb (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (by omega), hj⟩)
      exact PVGFour.Duality.V_anti s α hjm (hZ j hj)
    · simp only [δ, dite_eq_right h]
      exact PVGFour.Duality.zero_mem_V s α m
  have hsmall : ∀ ε > (0 : ℝ), ∃ n : ℕ, 1 / ((n : ℝ) + 1) < ε := fun ε hε =>
    exists_nat_one_div_lt hε
  have h0 : Tendsto δ atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨m, hm⟩ := hsmall ε hε
    filter_upwards [hδV m] with k hk
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt hk.1 hm
  have hin : ∀ a ∈ A, InA δ s a := by
    intro a ha ε hε
    have h1 : a ∈ range α := by rw [hα]; exact ha
    obtain ⟨i, rfl⟩ := h1
    obtain ⟨m, hm⟩ := hsmall ε hε
    filter_upwards [hδV (max m i)] with k hk n
    have h2 := hk.2 i (le_max_right _ _) n
    refine le_trans h2 (le_trans ?_ hm.le)
    exact one_div_le_one_div_of_le (by positivity) (by
      have : (m : ℝ) ≤ (max m i : ℕ) := by exact_mod_cast le_max_left m i
      linarith)
  refine ⟨δ, h0, hin, (PVG.Two.mem_nhds_gam δ O).2
    ⟨bset (Z 0) (1 / 5), PVG.Two.bset_mem (Z 0) (by norm_num), 1 / 4, by norm_num,
      fun x hx hxδ => hO1sub ?_⟩⟩
  show PVGFive.Finest.eHom s α x ∈ O1
  apply hO2sub
  obtain ⟨m, hm⟩ := exists_nat_ge |x|
  obtain ⟨k, hk⟩ := PVGFour.Duality.C_subset_Q (s := s) (α := α) m
  have hxQ : E x ∈ PVGFour.Reflexive.Q (V s α) k := hk (PVGFour.Duality.E_mem_C s α hm)
  obtain ⟨g1, hg1, he⟩ := hZg k (E x) hxQ (fun j y hy => by
    show ‖((x * y : ℝ) : T)‖ ≤ 1 / 4
    rw [mul_comm]
    show dint (y * x) ≤ 1 / 4
    cases j with
    | zero => exact le_trans (le_of_lt (hx y hy)) (by norm_num)
    | succ j =>
      have hyW : y ∈ W := mem_iUnion.2 ⟨j, hy⟩
      have h2 := hxδ (f ⟨y, hyW⟩)
      rwa [hδf] at h2)
  have hg : PVGFive.Finest.eHom s α x = g1 := PVGFour.Duality.val_injective he.symm
  rw [hg]
  exact hg1

/-- `γ_A` is generated by the `γ_δ` with `A ⊆ A(δ)`. -/
theorem gammaA_eq_iInf (A : AddSubgroup ℝ) (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0)) (hα : range α = (A : Set ℝ))
    (hA : A ≠ ⊥) :
    gamA s α = ⨅ δ : {δ : ℕ → ℝ // Tendsto δ atTop (𝓝 0) ∧ ∀ a ∈ A, InA δ s a}, gamTop δ.1 := by
  refine le_antisymm (le_iInf fun δ => gamA_le_gam s α A hpos hmono hq hα hA δ.1 δ.2.1 δ.2.2) ?_
  refine le_of_nhds0 _ _ (isTopologicalAddGroup_iInf fun δ => PVG.Two.gam_group δ.1)
    (gamA_group s α A hpos hmono hq hα hA) fun O hO => ?_
  obtain ⟨δ, h0, hin, h⟩ := exists_delta s α A hpos hmono hq hα hA O hO
  exact nhds_mono (iInf_le (fun δ : {δ : ℕ → ℝ // Tendsto δ atTop (𝓝 0) ∧ ∀ a ∈ A, InA δ s a} =>
    gamTop δ.1) ⟨δ, h0, hin⟩) h

/-- `γ_A` is locally quasi-convex. -/
theorem gammaA_lqc (A : AddSubgroup ℝ) (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0)) (hα : range α = (A : Set ℝ))
    (hA : A ≠ ⊥) : PVG.Two.LQC (gamA s α) := by
  intro W hW
  obtain ⟨δ, h0, hin, h⟩ := exists_delta s α A hpos hmono hq hα hA W hW
  have hle := gamA_le_gam s α A hpos hmono hq hα hA δ h0 hin
  obtain ⟨S, hS, hnb, hsub⟩ := PVG.Two.gam_lqc δ W h
  exact ⟨S, fun χ hχ => continuous_le_dom hle (hS χ hχ), nhds_mono hle hnb, hsub⟩

/-! ## `γ_A` is not generated by countably many `γ_δ` -/

/-- A property of the pairs `(i, m)` holds for all large codes if it holds for all large `i` and, for
each `i`, for all large `m`. -/
lemma eventually_unpair (P : ℕ → ℕ → Prop) (I : ℕ) (h1 : ∀ i ≥ I, ∀ m, P i m)
    (h2 : ∀ i, ∀ᶠ m in atTop, P i m) :
    ∀ᶠ t : ℕ in atTop, P (Nat.unpair t).1 (Nat.unpair t).2 := by
  have h3 : ∀ i, ∃ M, ∀ m ≥ M, P i m := fun i => eventually_atTop.1 (h2 i)
  choose M hM using h3
  let F : Finset ℕ := (Finset.range I).biUnion fun i =>
    (Finset.range (M i)).image fun m => Nat.pair i m
  refine eventually_atTop.2 ⟨F.sup id + 1, fun t ht => ?_⟩
  rcases le_or_gt I (Nat.unpair t).1 with hi | hi
  · exact h1 _ hi _
  · rcases le_or_gt (M (Nat.unpair t).1) (Nat.unpair t).2 with hm | hm
    · exact hM _ _ hm
    · have hmem : t ∈ F := Finset.mem_biUnion.2 ⟨(Nat.unpair t).1, Finset.mem_range.2 hi,
        Finset.mem_image.2 ⟨(Nat.unpair t).2, Finset.mem_range.2 hm, Nat.pair_unpair t⟩⟩
      have := Finset.le_sup (f := id) hmem
      simp only [id_eq] at this
      omega

/-- `γ_δ` does not give `γ_A`, and no countably many `γ_δ` generate it. -/
theorem gammaA_ne_countable (A : AddSubgroup ℝ) (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0)) (hα : range α = (A : Set ℝ))
    (hA : A ≠ ⊥) (d : ℕ → ℕ → ℝ) (hd : ∀ i, Tendsto (d i) atTop (𝓝 0)) :
    gamA s α ≠ ⨅ i, gamTop (d i) := by
  classical
  intro heq
  have hmem : ∀ i, α i ∈ A := fun i => by
    show α i ∈ (A : Set ℝ)
    rw [← hα]
    exact mem_range_self i
  have hAd : ∀ i, ∀ a ∈ A, InA (d i) s a := by
    intro i a ha
    have hle : gamA s α ≤ gamTop (d i) := heq ▸ iInf_le (fun i => gamTop (d i)) i
    refine (tb_dil_gam_iff s (d i) (hd i) a).1 fun W hW => ?_
    exact tb_of_trace s _ a (gammaA_trace s α A hα a ha) W (nhds_mono hle hW)
  have hN : ∀ i : ℕ, ∃ N : ℕ, ∀ k ≥ N, |d i k| ≤ 1 / ((i : ℝ) + 1) ∧
      ∀ j ≤ i, ∀ n, dint (α j * d i k * s n) ≤ 1 / ((i : ℝ) + 1) := by
    intro i
    have hpi : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    have h1 : ∀ᶠ k in atTop, |d i k| ≤ 1 / ((i : ℝ) + 1) := by
      have h := (hd i).abs
      rw [abs_zero] at h
      exact h.eventually_le_const hpi
    have h2 : ∀ᶠ k in atTop, ∀ j ∈ Finset.range (i + 1), ∀ n,
        dint (α j * d i k * s n) ≤ 1 / ((i : ℝ) + 1) :=
      (eventually_all_finset _).2 fun j _ => hAd i (α j) (hmem j) _ hpi
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h2)
    exact ⟨N, fun k hk => ⟨(hN k hk).1, fun j hj n =>
      (hN k hk).2 j (Finset.mem_range.2 (by omega)) n⟩⟩
  choose N hN using hN
  let δ : ℕ → ℝ := fun t => d t.unpair.1 (N t.unpair.1 + t.unpair.2)
  have hsmall : ∀ ε > (0 : ℝ), ∃ I : ℕ, ∀ i ≥ I, 1 / ((i : ℝ) + 1) ≤ ε := by
    intro ε hε
    obtain ⟨I, hI⟩ := exists_nat_one_div_lt hε
    refine ⟨I, fun i hi => le_trans ?_ hI.le⟩
    exact one_div_le_one_div_of_le (by positivity) (by
      have : (I : ℝ) ≤ i := by exact_mod_cast hi
      linarith)
  have h0 : Tendsto δ atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨I, hI⟩ := hsmall (ε / 2) (half_pos hε)
    have h := eventually_unpair (fun i m => dist (d i (N i + m)) 0 < ε) I
      (fun i hi m => by
        rw [Real.dist_eq, sub_zero]
        have h1 := (hN i (N i + m) (Nat.le_add_right _ _)).1
        have h2 := hI i hi
        linarith)
      (fun i => by
        have h1 := Metric.tendsto_nhds.1 (hd i) ε hε
        have h2 : Tendsto (fun m => N i + m) atTop atTop :=
          tendsto_atTop_mono (fun m => Nat.le_add_left m (N i)) tendsto_id
        exact h2.eventually h1)
    exact h
  have hin : ∀ a ∈ A, InA δ s a := by
    intro a ha ε hε
    have h1 : a ∈ range α := by rw [hα]; exact ha
    obtain ⟨j, rfl⟩ := h1
    obtain ⟨I, hI⟩ := hsmall ε hε
    exact eventually_unpair (fun i m => ∀ n, dint (α j * d i (N i + m) * s n) ≤ ε) (max I j)
      (fun i hi m n => le_trans
        ((hN i (N i + m) (Nat.le_add_right _ _)).2 j (le_trans (le_max_right _ _) hi) n)
        (hI i (le_trans (le_max_left _ _) hi)))
      (fun i => by
        have h2 : Tendsto (fun m => N i + m) atTop atTop :=
          tendsto_atTop_mono (fun m => Nat.le_add_left m (N i)) tendsto_id
        exact h2.eventually (hAd i (α j) ha ε hε))
  have hfine : ∀ i, gamTop δ ≤ gamTop (d i) := by
    intro i
    refine le_of_nhds0 _ _ (PVG.Two.gam_group δ) (PVG.Two.gam_group (d i)) fun W hW => ?_
    obtain ⟨B, hB, η, hη, hBW⟩ := (PVG.Two.mem_nhds_gam (d i) W).1 hW
    refine (PVG.Two.mem_nhds_gam δ W).2
      ⟨B ∩ bset ((Finset.range (N i)).image (d i)) η,
        Filter.inter_mem hB (PVG.Two.bset_mem _ hη), η, hη, fun x hx hxδ =>
        hBW x hx.1 fun k => ?_⟩
    rcases lt_or_ge k (N i) with hk | hk
    · exact (hx.2 (d i k) (Finset.mem_image_of_mem _ (Finset.mem_range.2 hk))).le
    · have h1 := hxδ (Nat.pair i (k - N i))
      have h2 : δ (Nat.pair i (k - N i)) = d i k := by
        simp only [δ, Nat.unpair_pair]
        rw [Nat.add_sub_cancel' hk]
      rwa [h2] at h1
  have hge : gamTop δ ≤ gamA s α := by
    rw [heq]
    exact le_iInf hfine
  -- so `γ_A = γ_δ`, and then the condition of rigidity holds, which `not_rigid` excludes
  refine PVGFour.Rigid.not_rigid A hpos hmono hq hα hA δ (fun i ε hε => ?_) fun O hO => ?_
  · exact hin (α i) (hmem i) ε hε
  · have hV : PVGFive.Finest.eHom s α ⁻¹' O ∈ @nhds ℝ (gamTop δ) 0 := by
      refine nhds_mono hge ?_
      rw [nhds_gamA]
      exact preimage_mem_comap hO
    obtain ⟨B, hB, η, hη, hBW⟩ := (PVG.Two.mem_nhds_gam δ _).1 hV
    obtain ⟨F0, η', hη', hF0⟩ := PVG.Two.exists_bset_subset hB
    obtain ⟨R, hR, hcov⟩ := reps {x | ∀ k, dint (δ k * x) ≤ η / 2} F0 hη'
    refine ⟨η / 2, half_pos hη, R, fun x hx => ?_⟩
    obtain ⟨f, hfR, hf⟩ := hcov x hx
    refine ⟨f, hfR, ?_⟩
    have h1 : x - f ∈ PVGFive.Finest.eHom s α ⁻¹' O := by
      refine hBW _ (hF0 hf) fun k => ?_
      rw [mul_sub]
      have h2 : dint (δ k * f) ≤ η / 2 := hR hfR k
      have h3 : dint (δ k * x) ≤ η / 2 := hx k
      exact (PVG.Two.dint_sub_le _ _).trans (by linarith)
    exact h1

/-! ## Rigidity with countably many coefficients -/

/-- The condition of rigidity. -/
def Rig (δ : ℕ → ℝ) : Prop :=
  ∀ γ : TopologicalSpace ℝ, @IsTopologicalAddGroup ℝ γ _ → usual ≤ γ →
    (∀ a, InA δ s a → Tb (@nhds ℝ γ 0) (dil a (Sset s))) →
      ∀ W ∈ @nhds ℝ γ 0, ∃ ε > (0 : ℝ), ∃ F : Finset ℝ,
        ∀ x : ℝ, (∀ k, dint (δ k * x) ≤ ε) → ∃ f ∈ F, x - f ∈ W

/-- `A(δ)` as a subgroup. -/
def Adelta (δ : ℕ → ℝ) : AddSubgroup ℝ where
  carrier := {a | InA δ s a}
  zero_mem' := fun ε hε => Eventually.of_forall fun k n => by
    simp only [zero_mul, PVG.Two.dint_zero]
    exact hε.le
  add_mem' := by
    intro a b ha hb ε hε
    filter_upwards [ha (ε / 2) (half_pos hε), hb (ε / 2) (half_pos hε)] with k hak hbk n
    have h : (a + b) * δ k * s n = a * δ k * s n + b * δ k * s n := by ring
    rw [h]
    exact (PVG.Lac.dint_add_le _ _).trans (by linarith [hak n, hbk n])
  neg_mem' := by
    intro a ha ε hε
    filter_upwards [ha ε hε] with k hk n
    have h : -a * δ k * s n = -(a * δ k * s n) := by ring
    rw [h, PVG.Lac.dint_neg]
    exact hk n

/-- With countably many coefficients, `δ` is rigid exactly when `γ_δ` is the usual topology, and then
`A(δ) = {0}`. -/
theorem rigid_iff (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0)) (δ : ℕ → ℝ)
    (h0 : Tendsto δ atTop (𝓝 0)) (hc : {a | InA δ s a}.Countable) :
    (Rig s δ ↔ gamTop δ = usual) ∧ (gamTop δ = usual → ∀ a, InA δ s a → a = 0) := by
  classical
  -- `s n → ∞`
  have hs_top : Tendsto s atTop atTop := by
    have h1 : ∀ᶠ n in atTop, s n / s (n + 1) ≤ 1 / 2 := hq.eventually_le_const (by norm_num)
    obtain ⟨n0, hn0⟩ := eventually_atTop.1 h1
    have h2 : ∀ k, s n0 * 2 ^ k ≤ s (n0 + k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h3 := hn0 (n0 + k) (Nat.le_add_right _ _)
        rw [div_le_iff₀ (hpos _)] at h3
        rw [pow_succ, ← add_assoc]
        linarith
    refine tendsto_atTop_atTop.2 fun M => ?_
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (M / s n0) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n0 + k, fun n hn => ?_⟩
    have h4 : M ≤ s n0 * 2 ^ k := by
      rw [div_lt_iff₀ (hpos _)] at hk
      rw [mul_comm]
      exact hk.le
    exact h4.trans ((h2 k).trans (hmono hn))
  -- `γ_δ = usual` forces `A(δ) = {0}`
  have hzero : gamTop δ = usual → ∀ a, InA δ s a → a = 0 := by
    intro heq a ha
    by_contra hne
    have htb := (tb_dil_gam_iff s δ h0 a).2 ha
    rw [heq] at htb
    obtain ⟨F, hF⟩ := htb (Metric.ball 0 1) (Metric.ball_mem_nhds _ one_pos)
    obtain ⟨M, hM⟩ := (F.image fun f => |f|).finite_toSet.bddAbove
    obtain ⟨n, hn⟩ := (hs_top.eventually_gt_atTop ((M + 1) / |a|)).exists
    obtain ⟨f, hfF, hf⟩ := hF (a * s n) ⟨s n, mem_insert_of_mem _ (Or.inl ⟨n, rfl⟩), rfl⟩
    have h1 : |f| ≤ M := hM (Finset.mem_image_of_mem _ hfF)
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hf
    have h2 : |a * s n| < M + 1 := by
      have := abs_sub_abs_le_abs_sub (a * s n) f
      linarith
    rw [abs_mul, abs_of_pos (hpos n)] at h2
    rw [div_lt_iff₀ (abs_pos.2 hne), mul_comm] at hn
    linarith
  -- `γ_δ = usual` gives rigidity
  have hback : gamTop δ = usual → Rig s δ := by
    intro heq γ hg hu _ W hW
    have h1 : Metric.closedBall (0 : ℝ) 1 ∈ @nhds ℝ (gamTop δ) 0 := by
      rw [heq]
      exact Metric.closedBall_mem_nhds _ one_pos
    obtain ⟨B, hB, η, hη, hBW⟩ := (PVG.Two.mem_nhds_gam δ _).1 h1
    obtain ⟨F0, η', hη', hF0⟩ := PVG.Two.exists_bset_subset hB
    obtain ⟨R, hR, hcov⟩ := reps {x | ∀ k, dint (δ k * x) ≤ η / 2} F0 hη'
    obtain ⟨M, hM⟩ := (R.image fun f => |f|).finite_toSet.bddAbove
    have hbd : ∀ x : ℝ, (∀ k, dint (δ k * x) ≤ η / 2) → x ∈ Icc (-(M + 1)) (M + 1) := by
      intro x hx
      obtain ⟨f, hfR, hf⟩ := hcov x hx
      have h2 : x - f ∈ Metric.closedBall (0 : ℝ) 1 := by
        refine hBW _ (hF0 hf) fun k => ?_
        rw [mul_sub]
        have h3 : dint (δ k * f) ≤ η / 2 := hR hfR k
        exact (PVG.Two.dint_sub_le _ _).trans (by linarith [hx k])
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h2
      have h4 : |f| ≤ M := hM (Finset.mem_image_of_mem _ hfR)
      have h5 := abs_sub_abs_le_abs_sub x f
      exact abs_le.1 (by linarith)
    obtain ⟨F, hF⟩ := cover_Icc (M + 1) W (nhds_mono hu hW)
    exact ⟨η / 2, half_pos hη, F, fun x hx => hF x (hbd x hx)⟩
  refine ⟨⟨fun hR => ?_, hback⟩, hzero⟩
  -- rigidity gives `γ_δ = usual`
  by_cases hA : Adelta s δ = ⊥
  · have htb0 : ∀ a, InA δ s a → Tb (@nhds ℝ usual 0) (dil a (Sset s)) := by
      intro a ha W hW
      have h1 : a ∈ Adelta s δ := ha
      rw [hA, AddSubgroup.mem_bot] at h1
      refine ⟨{0}, fun y hy => ⟨0, Finset.mem_singleton_self _, ?_⟩⟩
      obtain ⟨u, -, rfl⟩ := hy
      simp only [h1, zero_mul, sub_zero]
      exact mem_of_mem_nhds hW
    obtain ⟨ε, hε, F, hF⟩ := hR usual inferInstance le_rfl htb0 (Metric.ball 0 1)
      (Metric.ball_mem_nhds _ one_pos)
    obtain ⟨M, hM⟩ := (F.image fun f => |f|).finite_toSet.bddAbove
    have hbd : ∀ x : ℝ, (∀ k, dint (δ k * x) ≤ ε) → |x| ≤ M + 1 := by
      intro x hx
      obtain ⟨f, hfF, hf⟩ := hF x hx
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hf
      have h4 : |f| ≤ M := hM (Finset.mem_image_of_mem _ hfF)
      have h5 := abs_sub_abs_le_abs_sub x f
      linarith
    refine le_antisymm ?_ (usual_le_gam δ h0)
    refine le_of_nhds0 _ _ (PVG.Two.gam_group δ) inferInstance fun W hW => ?_
    obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
    let C : Set ℝ := Icc (-(M + 1)) (M + 1) ∩ {x | r ≤ |x|}
    have hC : IsCompact C := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
    have hCb : @IsClosed ℝ bohrTop C := by
      have h1 : @IsCompact ℝ bohrTop C := by
        have h := @IsCompact.image ℝ ℝ usual bohrTop C id hC (continuous_id_iff_le.2 usual_le_bohr)
        rwa [image_id] at h
      exact @IsCompact.isClosed ℝ bohrTop bohr_t2 C h1
    have hB : Cᶜ ∈ @nhds ℝ bohrTop 0 := by
      refine @IsOpen.mem_nhds ℝ bohrTop 0 Cᶜ (@IsClosed.isOpen_compl ℝ bohrTop C hCb) fun h => ?_
      have h1 : r ≤ |(0 : ℝ)| := h.2
      rw [abs_zero] at h1
      linarith
    refine (PVG.Two.mem_nhds_gam δ W).2 ⟨Cᶜ, hB, ε, hε, fun x hx hxδ => hrW ?_⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    by_contra hc'
    exact hx ⟨abs_le.1 (hbd x hxδ), not_lt.1 hc'⟩
  · exfalso
    have hne : (Adelta s δ : Set ℝ).Nonempty := ⟨0, (Adelta s δ).zero_mem⟩
    have hcA : (Adelta s δ : Set ℝ).Countable := hc
    obtain ⟨β, hβ⟩ := hcA.exists_eq_range hne
    have hmem : ∀ i, β i ∈ Adelta s δ := fun i => by
      show β i ∈ (Adelta s δ : Set ℝ)
      rw [hβ]
      exact mem_range_self i
    refine PVGFour.Rigid.not_rigid (Adelta s δ) hpos hmono hq hβ.symm hA δ
      (fun i ε hε => hmem i ε hε) fun O hO => ?_
    have htbA : ∀ a, InA δ s a → Tb (@nhds ℝ (gamA s β) 0) (dil a (Sset s)) := fun a ha =>
      tb_of_trace s _ a (gammaA_trace s β (Adelta s δ) hβ.symm a ha)
    have hV : PVGFive.Finest.eHom s β ⁻¹' O ∈ @nhds ℝ (gamA s β) 0 := by
      rw [nhds_gamA]
      exact preimage_mem_comap hO
    obtain ⟨ε, hε, F, hF⟩ := hR (gamA s β)
      (gamA_group s β (Adelta s δ) hpos hmono hq hβ.symm hA) (usual_le_gamA s β) htbA _ hV
    exact ⟨ε, hε, F, fun x hx => hF x hx⟩

end Serving
end PVGFive
