import Mathlib
import LeanCheck.PVGFiveSparse
import LeanCheck.PVGFiveServing
import LeanCheck.PVGTwoClassical

/-!
# The finest group topologies inside the two modifications (Lean check)

`s`, `Is`, `IsZ` as in `PVGFiveSparse`.  `γ_Z` (`gZ`) is the topology of `PVGFiveServing` for the
group of integer coefficients.  The order of topologies is Mathlib's: `t₁ ≤ t₂` means that `t₁` is
finer, so "`γ` is contained in `τ`" reads `τ ≤ γ`.

* `finest_in_mod_Is` : the Bohr topology is a group topology contained in the modification for `Is`,
  and it is finer than every group topology contained in that modification.
* `finest_in_mod_IsZ` : `γ_Z` is a group topology contained in the modification for `IsZ`, it is
  finer than every such group topology, and it is not the Bohr topology.
* `nhds_mod_ne` : the neighbourhood filter at `0` of the modification is not that of a group
  topology (so with `vicinity_ne_nhds` the three filters at `0` are different).

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

open Filter Topology Set Pointwise
open scoped Classical

set_option warn.classDefReducibility false
set_option linter.style.haveILetI false

namespace PVGFive
namespace Sparse

open PVG PVG.Q95 PVG.Lac
open PVGFive.Serving (gamA Trace Jset usual)
open PVGFour.Duality (E Coh incl)

variable {s : ℕ → ℝ}

/-- The topological modification for the ideal `I`. -/
abbrev tmod (I : Set (Set ℝ)) : TopologicalSpace ℝ := modTop (@xiConv ℝ bohrTop I)

/-! ### General facts about the modification -/

/-- The Bohr topology is contained in the modification. -/
lemma tmod_le_bohr (I : Set (Set ℝ)) : tmod I ≤ bohrTop := by
  intro U hU
  refine (open_iff I U).2 fun J _ => ?_
  let tB : TopologicalSpace ℝ := bohrTop
  have hc : IsClosed Uᶜ := hU.isClosed_compl
  have h1 : closure (J \ U) ⊆ Uᶜ := closure_minimal (fun x hx => hx.2) hc
  exact Set.eq_empty_iff_forall_notMem.2 fun x hx => h1 hx.1 hx.2

/-- The modification is contained in the usual topology if `I` has the bounded intervals. -/
lemma usual_le_tmod {I : Set (Set ℝ)} (hI : ∀ x : ℝ, Icc (x - 1) (x + 1) ∈ I) :
    usual ≤ tmod I := by
  intro U hU
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have hcl := (open_iff I U).1 hU _ (hI x)
  have h1 : x ∉ @closure ℝ bohrTop (Icc (x - 1) (x + 1) \ U) := by
    intro h
    have : x ∈ @closure ℝ bohrTop (Icc (x - 1) (x + 1) \ U) ∩ U := ⟨h, hx⟩
    rw [hcl] at this
    exact this
  have h2 : x ∉ closure (Icc (x - 1) (x + 1) \ U) := by
    intro h
    refine h1 ?_
    have hc : @Continuous ℝ ℝ usual bohrTop id := continuous_id_iff_le.2 PVGFive.Serving.usual_le_bohr
    have h3 := @image_closure_subset_closure_image ℝ ℝ usual bohrTop id
      (Icc (x - 1) (x + 1) \ U) hc x ⟨x, h, rfl⟩
    rwa [image_id] at h3
  have h4 : (closure (Icc (x - 1) (x + 1) \ U))ᶜ ∈ 𝓝 x :=
    isClosed_closure.isOpen_compl.mem_nhds h2
  have h5 : Icc (x - 1) (x + 1) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  refine mem_of_superset (inter_mem h4 h5) fun y hy => ?_
  by_contra hyU
  exact hy.1 (subset_closure ⟨hy.2, hyU⟩)

/-- A topology between the modification and the Bohr topology induces the Bohr topology on every
member of the ideal. -/
lemma induced_eq_of_le {I : Set (Set ℝ)} {J : Set ℝ} (hJ : J ∈ I) (γ : TopologicalSpace ℝ)
    (h1 : tmod I ≤ γ) (h2 : γ ≤ bohrTop) :
    TopologicalSpace.induced (Subtype.val : J → ℝ) γ
      = TopologicalSpace.induced (Subtype.val : J → ℝ) bohrTop := by
  refine le_antisymm (induced_mono h2) ?_
  intro W hW
  obtain ⟨U, hU, rfl⟩ := (@isOpen_induced_iff J ℝ γ W Subtype.val).1 hW
  have hcl := (open_iff I U).1 (h1 U hU) J hJ
  refine (@isOpen_induced_iff J ℝ bohrTop _ Subtype.val).2
    ⟨(@closure ℝ bohrTop (J \ U))ᶜ, ?_, ?_⟩
  · exact (@isOpen_compl_iff ℝ _ bohrTop).2 (@isClosed_closure ℝ bohrTop _)
  · ext z
    constructor
    · intro hz
      by_contra hzU
      exact hz (@subset_closure ℝ bohrTop _ _ ⟨z.2, hzU⟩)
    · intro hzU hz
      have : (z : ℝ) ∈ @closure ℝ bohrTop (J \ U) ∩ U := ⟨hz, hzU⟩
      rw [hcl] at this
      exact this

/-! ### The sets `J_a` and the intervals -/

lemma Jset_mem_Is (a : ℝ) : Jset s a ∈ Is s := by
  refine ⟨1, [a, -a], ?_⟩
  rintro x ⟨t, ht, u, hu, v, hv, rfl⟩
  refine ⟨t, abs_le.1 ht, a * u + ((-a) * v + 0), ?_, by ring⟩
  exact ⟨a * u, ⟨u, hu, rfl⟩, (-a) * v + 0, ⟨(-a) * v, ⟨v, hv, rfl⟩, 0, rfl, rfl⟩, rfl⟩

lemma Jset_mem_IsZ (k : ℤ) : Jset s (k : ℝ) ∈ IsZ s := by
  refine ⟨1, [(k : ℝ), -(k : ℝ)], ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨k, rfl⟩
    · exact ⟨-k, by push_cast; ring⟩
  · rintro x ⟨t, ht, u, hu, v, hv, rfl⟩
    refine ⟨t, abs_le.1 ht, (k : ℝ) * u + ((-(k : ℝ)) * v + 0), ?_, by ring⟩
    exact ⟨(k : ℝ) * u, ⟨u, hu, rfl⟩, (-(k : ℝ)) * v + 0,
      ⟨(-(k : ℝ)) * v, ⟨v, hv, rfl⟩, 0, rfl, rfl⟩, rfl⟩

lemma Icc_mem_IsZ (x : ℝ) : Icc (x - 1) (x + 1) ∈ IsZ s := by
  refine ⟨|x| + 1, [], by simp, fun y hy => ?_⟩
  refine ⟨y, ?_, 0, rfl, add_zero y⟩
  have h1 := neg_abs_le x
  have h2 := le_abs_self x
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-! ### The real coefficients -/

lemma unbounded_range (hs : Fast s) : ∀ M : ℝ, ∃ t ∈ range s, M < |t| := by
  have h : ∀ M : ℝ, ∃ n, M < s n := by
    intro M
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.ratio.eventually_ge_atTop 2)
    have h2 : ∀ j : ℕ, 2 ^ j * s N ≤ s (N + j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have h3 := (le_div_iff₀ (hs.pos (N + j))).1 (hN (N + j) (by omega))
        have h4 : 2 ^ (j + 1) * s N = 2 * (2 ^ j * s N) := by ring
        rw [h4, ← add_assoc]
        linarith
    have h5 : Tendsto (fun j : ℕ => (2 : ℝ) ^ j * s N) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const (hs.pos N)
    obtain ⟨j, hj⟩ := (h5.eventually_gt_atTop M).exists
    exact ⟨N + j, lt_of_lt_of_le hj (h2 j)⟩
  intro M
  obtain ⟨n, hn⟩ := h M
  exact ⟨s n, mem_range_self n, hn.trans_le (le_abs_self _)⟩

/-- The Bohr topology is the finest group topology contained in the modification for `Is`. -/
theorem finest_in_mod_Is (hs : Fast s) :
    @IsTopologicalAddGroup ℝ bohrTop _ ∧ tmod (Is s) ≤ bohrTop ∧
      ∀ γ : TopologicalSpace ℝ, @IsTopologicalAddGroup ℝ γ _ → tmod (Is s) ≤ γ → bohrTop ≤ γ := by
  refine ⟨bohr_isTopologicalAddGroup, tmod_le_bohr _, fun γ hg hγ => ?_⟩
  set γ' : TopologicalSpace ℝ := γ ⊓ bohrTop with hγ'
  have hg' : @IsTopologicalAddGroup ℝ γ' _ := topologicalAddGroup_inf hg bohr_isTopologicalAddGroup
  have h1 : tmod (Is s) ≤ γ' := le_inf hγ (tmod_le_bohr _)
  have h2 : γ' ≤ bohrTop := inf_le_right
  have h3 : usual ≤ γ' :=
    le_trans (usual_le_tmod fun x => IsZ_sub_Is _ (Icc_mem_IsZ x)) h1
  have htb : ∀ a : ℝ, PVG.Two.Tb (@nhds ℝ γ' 0) (PVG.Two.dil a (range s)) := by
    intro a W hW
    have htr : Trace s γ' a := induced_eq_of_le (Jset_mem_Is a) γ' h1 h2
    obtain ⟨F, hF⟩ := PVGFive.Serving.tb_of_trace s γ' a htr W hW
    refine ⟨F, fun y hy => hF y ?_⟩
    obtain ⟨t, ht, rfl⟩ := hy
    exact ⟨t, Or.inr (Or.inl ht), rfl⟩
  have heu : PVG.Two.euclidNhds 0 ≤ @nhds ℝ γ' 0 := by
    have h4 : @Continuous ℝ ℝ usual γ' id := continuous_id_iff_le.2 h3
    exact @Continuous.tendsto ℝ ℝ usual γ' id h4 0
  have h5 := PVG.Two.bohr_of_dilates γ' hg' heu (range s) (unbounded_range hs) htb
  exact le_trans h5 inf_le_left

/-! ### The integer coefficients -/

/-- The integers as coefficients. -/
noncomputable def al (n : ℕ) : ℝ := ((Equiv.intEquivNat.symm n : ℤ) : ℝ)

lemma range_al : range al = (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) := by
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨Equiv.intEquivNat.symm n, by simp [al]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨Equiv.intEquivNat k, by simp [al]⟩

lemma zmultiples_ne_bot : AddSubgroup.zmultiples (1 : ℝ) ≠ ⊥ := by
  rw [Ne, AddSubgroup.zmultiples_eq_bot]
  exact one_ne_zero

variable (s) in
/-- `γ_Z`. -/
noncomputable def gZ : TopologicalSpace ℝ := gamA s al

lemma ratio0 (hs : Fast s) : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0) := by
  refine hs.ratio.inv_tendsto_atTop.congr fun n => ?_
  rw [Pi.inv_apply, inv_div]

lemma E_mem_sumS : ∀ (l : List ℝ), (∀ a ∈ l, ∃ k : ℤ, a = k) →
    ∃ m, ∀ y ∈ sumS s l, E y ∈ PVGFour.Duality.C s al m
  | [], _ => by
    refine ⟨0, fun y hy => ?_⟩
    have h0 : y = 0 := hy
    exact PVGFour.Duality.E_mem_C s al (by simp [h0])
  | a :: l, hl => by
    obtain ⟨m, hm⟩ := E_mem_sumS l fun b hb => hl b (List.mem_cons_of_mem _ hb)
    obtain ⟨k, hk⟩ := hl a List.mem_cons_self
    obtain ⟨i, hi⟩ : a ∈ range al := by
      rw [range_al]
      exact ⟨k, by simp [hk]⟩
    refine ⟨(i + 1) + m, ?_⟩
    rintro _ ⟨u, ⟨σ, hσ, rfl⟩, w, hw, rfl⟩
    have hterm : E (al i * σ) ∈ PVGFour.Duality.C s al (i + 1) := by
      have h := PVGFour.Duality.term_mem_C s al i (h := E σ)
        (subset_closure (mem_image_of_mem _ hσ))
      have e1 : (fun y => E σ (al i * y)) = E (al i * σ) := by
        funext y
        show ((σ * (al i * y) : ℝ) : AddCircle (1 : ℝ)) = ((al i * σ * y : ℝ) : AddCircle (1 : ℝ))
        congr 1
        ring
      rwa [e1] at h
    simp only [smul_eq_mul]
    rw [PVGFour.Duality.E_add, ← hi]
    exact PVGFour.Duality.add_mem_C s al hterm (hm w hw)

/-- A set that `E` maps into one of the compact sets: `γ_Z` and the Bohr topology agree on it. -/
lemma induced_gZ_eq {J : Set ℝ} {m : ℕ} (hm : ∀ x ∈ J, E x ∈ PVGFour.Duality.C s al m) :
    TopologicalSpace.induced (Subtype.val : J → ℝ) (gZ s)
      = TopologicalSpace.induced (Subtype.val : J → ℝ) bohrTop := by
  refine le_antisymm (induced_mono (PVGFive.Serving.gamA_le_bohr s al)) ?_
  let tJ : TopologicalSpace J := TopologicalSpace.induced Subtype.val bohrTop
  have hE : @Continuous J (ℝ → AddCircle (1 : ℝ)) tJ _ (fun x => E x.1) := by
    have h : tJ = TopologicalSpace.induced (fun x : J => E x.1) inferInstance := by
      show TopologicalSpace.induced Subtype.val bohrTop = _
      rw [PVGFive.Serving.bohr_eq, induced_compose]
      rfl
    rw [h]
    exact continuous_induced_dom
  have hc : @Continuous J (Coh s al) tJ _ (fun x => PVGFive.Finest.eHom s al x.1) := by
    have h1 : @Continuous J (PVGFour.Duality.C s al m) tJ _ (fun x => ⟨E x.1, hm x.1 x.2⟩) :=
      @Continuous.subtype_mk _ _ _ tJ _ _ hE _
    have h2 : (fun x : J => PVGFive.Finest.eHom s al x.1)
        = incl s al m ∘ fun x => ⟨E x.1, hm x.1 x.2⟩ := rfl
    rw [h2]
    exact @Continuous.comp _ _ _ tJ _ _ _ _ (PVGFour.Duality.continuous_incl m) h1
  have h3 : @Continuous J ℝ tJ (gamA s al) Subtype.val := continuous_induced_rng.2 hc
  exact continuous_iff_le_induced.1 h3

/-- `γ_Z` is contained in the modification for `IsZ`. -/
lemma tmod_le_gZ : tmod (IsZ s) ≤ gZ s := by
  intro U hU
  refine (open_iff (IsZ s) U).2 fun J hJ => ?_
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hxc, hxU⟩
  obtain ⟨h, l, hl, hJsub⟩ := hJ
  obtain ⟨m, hm⟩ := E_mem_sumS (s := s) l hl
  set J' : Set ℝ := insert x J with hJ'
  have hJ'm : ∀ y ∈ J', E y ∈ PVGFour.Duality.C s al (max ⌈|x|⌉₊ (⌈|h|⌉₊ + m)) := by
    intro y hy
    rcases hy with rfl | hy
    · exact PVGFour.Duality.C_mono s al (le_max_left _ _)
        (PVGFour.Duality.E_mem_C s al (Nat.le_ceil _))
    · obtain ⟨t, ht, w, hw, rfl⟩ := hJsub hy
      refine PVGFour.Duality.C_mono s al (le_max_right _ _) ?_
      rw [PVGFour.Duality.E_add]
      refine PVGFour.Duality.add_mem_C s al (PVGFour.Duality.E_mem_C s al ?_) (hm w hw)
      exact ((abs_le.2 ⟨ht.1, ht.2⟩).trans (le_abs_self h)).trans (Nat.le_ceil _)
  have heq := induced_gZ_eq hJ'm
  have hW : @IsOpen J' (TopologicalSpace.induced Subtype.val (gZ s)) (Subtype.val ⁻¹' U) :=
    (@isOpen_induced_iff J' ℝ (gZ s) _ Subtype.val).2 ⟨U, hU, rfl⟩
  rw [heq] at hW
  obtain ⟨O, hO, hOU⟩ := (@isOpen_induced_iff J' ℝ bohrTop _ Subtype.val).1 hW
  have hxJ' : x ∈ J' := mem_insert _ _
  have hxO : x ∈ O := by
    have : (⟨x, hxJ'⟩ : J') ∈ Subtype.val ⁻¹' O := by
      rw [hOU]
      exact hxU
    exact this
  obtain ⟨y, hyO, hyJ, hyU⟩ := (@mem_closure_iff ℝ bohrTop _ _).1 hxc O hO hxO
  have : (⟨y, mem_insert_of_mem _ hyJ⟩ : J') ∈ Subtype.val ⁻¹' O := hyO
  rw [hOU] at this
  exact hyU this

/-- `γ_Z` is the finest group topology contained in the modification for `IsZ`; it is strictly
finer than the Bohr topology. -/
theorem finest_in_mod_IsZ (hs : Fast s) :
    @IsTopologicalAddGroup ℝ (gZ s) _ ∧ tmod (IsZ s) ≤ gZ s ∧ gZ s ≤ bohrTop ∧ gZ s ≠ bohrTop ∧
      ∀ γ : TopologicalSpace ℝ, @IsTopologicalAddGroup ℝ γ _ → tmod (IsZ s) ≤ γ → gZ s ≤ γ := by
  have hmono : Monotone s := hs.mono.monotone
  have hq := ratio0 hs
  have hgZ : @IsTopologicalAddGroup ℝ (gZ s) _ :=
    PVGFive.Serving.gamA_group s al _ hs.pos hmono hq range_al zmultiples_ne_bot
  refine ⟨hgZ, tmod_le_gZ, PVGFive.Serving.gamA_le_bohr s al,
    PVGFive.Serving.gammaA_ne_bohr s al _ hs.pos hmono hq range_al zmultiples_ne_bot,
    fun γ hg hγ => ?_⟩
  set γ' : TopologicalSpace ℝ := γ ⊓ gZ s with hγ'
  have hg' : @IsTopologicalAddGroup ℝ γ' _ := topologicalAddGroup_inf hg hgZ
  have h1 : tmod (IsZ s) ≤ γ' := le_inf hγ tmod_le_gZ
  have h2 : γ' ≤ bohrTop := le_trans inf_le_right (PVGFive.Serving.gamA_le_bohr s al)
  have h3 : usual ≤ γ' := le_trans (usual_le_tmod Icc_mem_IsZ) h1
  have htb : ∀ a ∈ AddSubgroup.zmultiples (1 : ℝ),
      PVGFive.Serving.Tb (@nhds ℝ γ' 0) (PVGFive.Serving.dil a (PVGFour.Duality.Sset s)) := by
    rintro a ⟨k, rfl⟩
    have hk : (k • (1 : ℝ)) = (k : ℝ) := by simp
    simp only [hk]
    exact PVGFive.Serving.tb_of_trace s γ' _ (induced_eq_of_le (Jset_mem_IsZ k) γ' h1 h2)
  have h4 := PVGFive.Serving.gamA_finer s al _ hs.pos hmono hq range_al zmultiples_ne_bot γ' hg'
    h3 h2 htb
  exact le_trans h4 inf_le_left

/-! ### The three filters -/

lemma translate_mem_Is (x : ℝ) {J : Set ℝ} (hJ : J ∈ Is s) : (fun y => x + y) '' J ∈ Is s := by
  obtain ⟨h, l, hsub⟩ := hJ
  refine ⟨h + |x|, l, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨t, ht, w, hw, rfl⟩ := hsub hy
  refine ⟨x + t, ?_, w, hw, by ring⟩
  have h1 := neg_abs_le x
  have h2 := le_abs_self x
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

lemma translate_mem_IsZ' (x : ℝ) {J : Set ℝ} (hJ : J ∈ IsZ s) : (fun y => x + y) '' J ∈ IsZ s := by
  obtain ⟨h, l, hl, hsub⟩ := hJ
  refine ⟨h + |x|, l, hl, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨t, ht, w, hw, rfl⟩ := hsub hy
  refine ⟨x + t, ?_, w, hw, by ring⟩
  have h1 := neg_abs_le x
  have h2 := le_abs_self x
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Translations are continuous for the modification if the ideal is invariant. -/
lemma continuous_translate {I : Set (Set ℝ)}
    (hI : ∀ x : ℝ, ∀ J ∈ I, (fun y => x + y) '' J ∈ I) (x : ℝ) :
    @Continuous ℝ ℝ (tmod I) (tmod I) (fun y => x + y) := by
  refine (@continuous_def ℝ ℝ (tmod I) (tmod I) _).2 fun U hU => ?_
  refine (open_iff I _).2 fun J hJ => ?_
  rw [Set.eq_empty_iff_forall_notMem]
  rintro y ⟨hyc, hyU⟩
  let tB : TopologicalSpace ℝ := bohrTop
  haveI := bohr_isTopologicalAddGroup
  have hcl := (open_iff I U).1 hU _ (hI x J hJ)
  have h1 : x + y ∈ closure (((fun y => x + y) '' J) \ U) := by
    have h2 : Continuous (fun y : ℝ => x + y) := continuous_const_add x
    refine map_mem_closure h2 hyc ?_
    rintro z ⟨hzJ, hzU⟩
    exact ⟨⟨z, hzJ, rfl⟩, hzU⟩
  have : x + y ∈ closure (((fun y => x + y) '' J) \ U) ∩ U := ⟨h1, hyU⟩
  rw [hcl] at this
  exact this

/-- The neighbourhood filter at `0` of the modification is not that of a group topology. -/
theorem nhds_mod_ne (hs : Fast s) {I : Set (Set ℝ)} (hU : Uses s I)
    (hI : ∀ x : ℝ, ∀ J ∈ I, (fun y => x + y) '' J ∈ I) (γ : TopologicalSpace ℝ)
    (hg : @IsTopologicalAddGroup ℝ γ _) : @nhds ℝ (tmod I) 0 ≠ @nhds ℝ γ 0 := by
  intro h
  refine modTop_not_topAddGroup hs hU ?_
  have key : ∀ x : ℝ, @nhds ℝ (tmod I) x = @nhds ℝ γ x := by
    intro x
    have h1 : Filter.map (fun y => x + y) (@nhds ℝ (tmod I) 0) ≤ @nhds ℝ (tmod I) x := by
      have h2 := @Continuous.tendsto ℝ ℝ (tmod I) (tmod I) _ (continuous_translate hI x) 0
      rw [add_zero] at h2
      exact h2
    have h3 : Filter.map (fun y => -x + y) (@nhds ℝ (tmod I) x) ≤ @nhds ℝ (tmod I) 0 := by
      have h2 := @Continuous.tendsto ℝ ℝ (tmod I) (tmod I) _ (continuous_translate hI (-x)) x
      rw [neg_add_cancel] at h2
      exact h2
    have h4 : @nhds ℝ (tmod I) x ≤ Filter.map (fun y => x + y) (@nhds ℝ (tmod I) 0) := by
      have h5 := Filter.map_mono (m := fun y : ℝ => x + y) h3
      rw [Filter.map_map] at h5
      have h6 : (fun y : ℝ => x + y) ∘ (fun y => -x + y) = id := by
        funext y
        simp
      rwa [h6, Filter.map_id] at h5
    have h7 : Filter.map (fun y => x + y) (@nhds ℝ γ 0) = @nhds ℝ γ x := by
      let tg : TopologicalSpace ℝ := γ
      haveI := hg
      exact map_add_left_nhds_zero x
    rw [le_antisymm h4 h1, h, h7]
  have heq : tmod I = γ := TopologicalSpace.ext_nhds key
  show @IsTopologicalAddGroup ℝ (tmod I) _
  rw [heq]
  exact hg

theorem nhds_mod_ne_Is (hs : Fast s) (γ : TopologicalSpace ℝ)
    (hg : @IsTopologicalAddGroup ℝ γ _) : @nhds ℝ (tmod (Is s)) 0 ≠ @nhds ℝ γ 0 :=
  nhds_mod_ne hs uses_Is (fun x _ h => translate_mem_Is x h) γ hg

theorem nhds_mod_ne_IsZ (hs : Fast s) (γ : TopologicalSpace ℝ)
    (hg : @IsTopologicalAddGroup ℝ γ _) : @nhds ℝ (tmod (IsZ s)) 0 ≠ @nhds ℝ γ 0 :=
  nhds_mod_ne hs uses_IsZ (fun x _ h => translate_mem_IsZ' x h) γ hg

end Sparse
end PVGFive
