import Mathlib
import LeanCheck.PVGIndependence
import LeanCheck.PVGFourDuality

/-!
# The finest topology for countably many coefficients, for sparse sequences (Lean check)

`s n > 0` with `s n / s (n+1) → 0`, and `α : ℕ → ℝ` enumerates a countable additive subgroup `A`
of `ℝ`. The group `Coh s α` (`G_A`) is the union of the compact sets `C s α m` with the coherent
topology; `γ_A` is the topology that `x ↦ e x` induces on `ℝ` from it.

* `coarser_than_gammaA`: every group topology on the line that is finer than the Bohr topology,
  coarser than the Euclidean one, and makes every set `α i • S` totally bounded, is coarser than
  `γ_A`. It is stated for a topological group `X` with a homomorphism `j : ℝ →+ X`.
* `gammaA_admissible`: `γ_A` is itself such a topology (here `s` is monotone and `A ≠ 0`).

The independence theorem for the ultrafilter limits is `PVG.Q95.independence_finset`.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

namespace PVGFive
namespace Finest

open Filter Topology Set UniformSpace
open PVGFour.Duality PVGFour.Reflexive

variable (s α : ℕ → ℝ)

/-- The real point `e x` of `G_A`. -/
def eC (x : ℝ) : Coh s α :=
  Coh.mk (E x) ((mem_Gsub s α).2 ⟨⌈|x|⌉₊, E_mem_C s α (Nat.le_ceil _)⟩)

lemma val_eC (x : ℝ) : (eC s α x).val = E x := rfl

/-- A point of the closure of the values of a sequence is a value, or a limit along a free
ultrafilter. -/
lemma mem_closure_range_cases {H : Type*} [TopologicalSpace H] [T2Space H] (g : ℕ → H) {z : H}
    (hz : z ∈ closure (range g)) :
    z ∈ range g ∨ ∃ U : Ultrafilter ℕ, PVG.Q95.Free U ∧ Tendsto g U (𝓝 z) := by
  have : (comap g (𝓝 z)).NeBot := comap_neBot fun t ht => by
    obtain ⟨w, hwt, n, rfl⟩ := mem_closure_iff_nhds.1 hz t ht
    exact ⟨n, hwt⟩
  have hU : Tendsto g (Ultrafilter.of (comap g (𝓝 z))) (𝓝 z) :=
    tendsto_comap.mono_left (Ultrafilter.of_le _)
  rcases (Ultrafilter.of (comap g (𝓝 z))).le_cofinite_or_eq_pure with h | ⟨a, ha⟩
  · exact Or.inr ⟨_, h, hU⟩
  · refine Or.inl ⟨a, ?_⟩
    rw [ha, Ultrafilter.coe_pure] at hU
    exact tendsto_nhds_unique (tendsto_pure_nhds g a) hU

section Completion

variable {X : Type*} [AddCommGroup X] [UniformSpace X] [IsUniformAddGroup X]
variable (j : ℝ →+ X)

/-- The line in the completion of `X`. -/
noncomputable def ι : ℝ →+ Completion X := (Completion.toCompl (α := X)).comp j

lemma ι_apply (x : ℝ) : ι j x = ((j x : X) : Completion X) := rfl

/-- The closure of `α i • S` in the completion. -/
def Kc (i : ℕ) : Set (Completion X) := closure ((fun v => ι j (α i * v)) '' Sset s)

variable (htb : ∀ i, TotallyBounded ((fun v => j (α i * v)) '' Sset s))

include htb in
lemma isCompact_Kc (i : ℕ) : IsCompact (Kc s α j i) := by
  have h : TotallyBounded ((fun v => ι j (α i * v)) '' Sset s) := by
    have := (htb i).image (Completion.uniformContinuous_coe X)
    rw [image_image] at this
    exact this
  exact isCompact_iff_totallyBounded_isComplete.2 ⟨h.closure, isClosed_closure.isComplete⟩

variable (A : AddSubgroup ℝ) (hα : range α = (A : Set ℝ))

include htb hα in
lemma exists_lim (U : Ultrafilter ℕ) (c : A) :
    ∃ z : Completion X, Tendsto (fun n => ι j ((c : ℝ) * s n)) U (𝓝 z) := by
  obtain ⟨i, hi⟩ : (c : ℝ) ∈ range α := by rw [hα]; exact c.2
  have hmem : ∀ n, ι j ((c : ℝ) * s n) ∈ Kc s α j i := fun n =>
    subset_closure ⟨s n, mem_insert_of_mem _ (Or.inl ⟨n, rfl⟩), by simp only [hi]⟩
  obtain ⟨z, -, hz⟩ := (isCompact_Kc s α j htb i).ultrafilter_le_nhds
    (U.map fun n => ι j ((c : ℝ) * s n)) (le_principal_iff.2 (mem_map.2 (univ_mem' hmem)))
  exact ⟨z, hz⟩

/-- `lim_U c s_n` in the completion. -/
noncomputable def ell (U : Ultrafilter ℕ) (c : A) : Completion X :=
  (exists_lim s α j htb A hα U c).choose

lemma tendsto_ell (U : Ultrafilter ℕ) (c : A) :
    Tendsto (fun n => ι j ((c : ℝ) * s n)) U (𝓝 (ell s α j htb A hα U c)) :=
  (exists_lim s α j htb A hα U c).choose_spec

noncomputable def ellHom (U : Ultrafilter ℕ) : A →+ Completion X :=
  AddMonoidHom.mk' (ell s α j htb A hα U) fun c c' => by
    refine tendsto_nhds_unique (tendsto_ell s α j htb A hα U (c + c')) ?_
    refine ((tendsto_ell s α j htb A hα U c).add (tendsto_ell s α j htb A hα U c')).congr
      fun n => ?_
    simp only [AddSubgroup.coe_add, add_mul, map_add]

/-- Free ultrafilters. -/
abbrev FU := {U : Ultrafilter ℕ // PVG.Q95.Free U}

/-- A real number and finitely many limits. -/
noncomputable def Φ : ℝ × (FU →₀ A) →+ Completion X :=
  (ι j).coprod (Finsupp.liftAddHom fun U : FU => ellHom s α j htb A hα U.1)

lemma Φ_apply (u : ℝ) (f : FU →₀ A) :
    Φ s α j htb A hα (u, f) = ι j u + ∑ U ∈ f.support, ell s α j htb A hα U.1 (f U) := by
  simp [Φ, Finsupp.liftAddHom_apply, Finsupp.sum, ellHom]

lemma ι_mem (x : ℝ) : ι j x ∈ (Φ s α j htb A hα).range :=
  ⟨(x, 0), by simp [Φ_apply]⟩

lemma Kc_subset (i : ℕ) : Kc s α j i ⊆ ((Φ s α j htb A hα).range : Set (Completion X)) := by
  have hαA : α i ∈ A := by
    have : α i ∈ range α := ⟨i, rfl⟩
    rwa [hα] at this
  have key : ∀ c : A, ∀ z ∈ closure (range fun n => ι j ((c : ℝ) * s n)),
      z ∈ (Φ s α j htb A hα).range := by
    intro c z hz
    rcases mem_closure_range_cases _ hz with ⟨n, rfl⟩ | ⟨U, hU, ht⟩
    · exact ι_mem s α j htb A hα _
    · refine ⟨(0, Finsupp.single ⟨U, hU⟩ c), ?_⟩
      have h : ell s α j htb A hα U c = z :=
        tendsto_nhds_unique (tendsto_ell s α j htb A hα U c) ht
      show ι j 0 + Finsupp.liftAddHom (fun U : FU => ellHom s α j htb A hα U.1)
          (Finsupp.single ⟨U, hU⟩ c) = z
      rw [map_zero, zero_add, Finsupp.liftAddHom_apply_single]
      exact h
  have hsplit : (fun v => ι j (α i * v)) '' Sset s
      = insert (ι j (α i * 0)) ((range fun n => ι j (α i * s n))
          ∪ range fun n => ι j ((-α i) * s n)) := by
    have h1 : (fun v => ι j (α i * v)) '' range s = range fun n => ι j (α i * s n) :=
      (range_comp (fun v => ι j (α i * v)) s).symm
    have h2 : (fun v => ι j (α i * v)) '' (range fun n => -s n)
        = range fun n => ι j ((-α i) * s n) := by
      rw [← range_comp]
      congr 1
      funext n
      simp only [Function.comp_apply, mul_neg, neg_mul]
    rw [Sset, image_insert_eq, image_union, h1, h2]
  intro z hz
  rw [Kc, hsplit, insert_eq, closure_union, closure_union, closure_singleton] at hz
  rcases hz with hz | hz | hz
  · rw [mem_singleton_iff] at hz
    rw [hz]
    exact ι_mem s α j htb A hα _
  · exact key ⟨α i, hαA⟩ z hz
  · exact key ⟨-α i, neg_mem hαA⟩ z hz

variable (χ : ℝ → X →+ T) (hχc : ∀ y, Continuous (χ y))
  (hχ : ∀ y x, χ y (j x) = ((x * y : ℝ) : T))

/-- The map from the completion into the group of all maps `ℝ → 𝕋`. -/
noncomputable def pr : Completion X →+ (ℝ → T) :=
  AddMonoidHom.pi fun y => (χ y).extension (hχc y)

lemma continuous_pr : Continuous (pr χ hχc) :=
  continuous_pi fun _ => Completion.continuous_extension

include hχ in
lemma pr_ι (x : ℝ) : pr χ hχc (ι j x) = E x := by
  funext y
  show (χ y).extension (hχc y) ((j x : X) : Completion X) = E x y
  rw [AddMonoidHom.extension_coe]
  exact hχ y x

include hχ in
lemma pr_ell (U : Ultrafilter ℕ) (c : A) (y : ℝ) :
    pr χ hχc (ell s α j htb A hα U c) y = ((c : ℝ) • PVG.Q95.L s U) y := by
  have h1 : Tendsto (fun n => pr χ hχc (ι j ((c : ℝ) * s n)) y) U
      (𝓝 (pr χ hχc (ell s α j htb A hα U c) y)) :=
    (((continuous_apply y).comp (continuous_pr χ hχc)).tendsto _).comp
      (tendsto_ell s α j htb A hα U c)
  have h2 : Tendsto (fun n => PVG.Q95.e (s n) ((c : ℝ) * y)) U
      (𝓝 (PVG.Q95.L s U ((c : ℝ) * y))) :=
    ((PVG.Q95.continuous_eval _).tendsto _).comp (PVG.Q95.tendsto_L s U)
  rw [PVG.Q95.smul_apply]
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  rw [pr_ι j χ hχc hχ]
  show ((((c : ℝ) * y) * s n : ℝ) : T) = ((((c : ℝ) * s n) * y : ℝ) : T)
  congr 1
  ring

include hχ in
/-- Nothing but `0` lies over `0`: this uses the independence theorem. -/
lemma kernel (hs0 : ∀ k, s k ≠ 0) (hs : Tendsto (fun k => |s (k + 1)| / |s k|) atTop atTop)
    (u : ℝ) (f : FU →₀ A) (h : pr χ hχc (Φ s α j htb A hα (u, f)) = 0) :
    Φ s α j htb A hα (u, f) = 0 := by
  classical
  have hsum : ∑ U ∈ f.support, (((f U : A) : ℝ) • PVG.Q95.L s U.1) = PVG.Q95.e (-u) := by
    ext y
    have hy := congrFun h y
    rw [Φ_apply, map_add, map_sum, pr_ι j χ hχc hχ, Pi.add_apply, Finset.sum_apply,
      Pi.zero_apply] at hy
    simp only [pr_ell s α j htb A hα χ hχc hχ] at hy
    rw [AddMonoidHom.finsetSum_apply, eq_neg_of_add_eq_zero_right hy]
    show -(E u y) = ((y * -u : ℝ) : T)
    rw [E, mul_neg, AddCircle.coe_neg, mul_comm]
  let γ : Ultrafilter ℕ → ℝ := fun U =>
    if hU : PVG.Q95.Free U then ((f ⟨U, hU⟩ : A) : ℝ) else 0
  have hγ : ∀ V : FU, γ V.1 = ((f V : A) : ℝ) := fun V => by
    simp only [γ, dite_eq_left V.2, Subtype.coe_eta]
  have hf : f = 0 := by
    refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun V hV => ?_)
    have h0 := PVG.Q95.independence_finset s hs0 hs
      (f.support.map (Function.Embedding.subtype _))
      (fun U hU => by
        obtain ⟨W, -, rfl⟩ := Finset.mem_map.1 hU
        exact W.2)
      γ (-u)
      (by
        rw [Finset.sum_map, ← hsum]
        refine Finset.sum_congr rfl fun W _ => ?_
        rw [Function.Embedding.subtype_apply, hγ])
      V.1 (Finset.mem_map_of_mem _ hV)
    rw [hγ] at h0
    exact Finsupp.mem_support_iff.1 hV (Subtype.ext h0)
  have hu : u = 0 := by
    by_contra hne
    rw [hf, Finsupp.support_zero, Finset.sum_empty] at hsum
    have h1 := DFunLike.congr_fun hsum (1 / (2 * u))
    rw [AddMonoidHom.zero_apply, PVG.Q95.e_apply] at h1
    have h2 : (1 / (2 * u)) * -u = -(1 / 2 : ℝ) := by field_simp
    rw [h2, AddCircle.coe_neg] at h1
    have h3 : (((1 : ℝ) / 2 : ℝ) : T) = 0 := neg_eq_zero.1 h1.symm
    have h4 := AddCircle.norm_half_period_eq (1 : ℝ)
    rw [h3, norm_zero, abs_one] at h4
    norm_num at h4
  rw [hu, hf]
  simp [Φ_apply]

include htb hα hχ in
/-- The completion receives `G_A`, compatibly with the line. -/
lemma exists_map (hs0 : ∀ k, s k ≠ 0)
    (hs : Tendsto (fun k => |s (k + 1)| / |s k|) atTop atTop)
    (hj : Continuous j) (hχc : ∀ y, Continuous (χ y)) :
    ∃ ψ : Coh s α → Completion X, Continuous ψ ∧ ∀ x, ψ (eC s α x) = ι j x := by
  have hKc := isCompact_Kc s α j htb
  let G := (Φ s α j htb A hα).range
  have hinj : ∀ z ∈ G, ∀ w ∈ G, pr χ hχc z = pr χ hχc w → z = w := by
    intro z hz w hw h
    obtain ⟨⟨u, f⟩, hp⟩ := G.sub_mem hz hw
    have h0 := kernel s α j htb A hα χ hχc hχ hs0 hs u f (by rw [hp, map_sub, h, sub_self])
    rw [hp] at h0
    exact sub_eq_zero.1 h0
  let comb' : ℕ → ℝ × (ℕ → ℕ → Completion X) → Completion X := fun m p =>
    ι j p.1 + ∑ a ∈ Finset.range m, ∑ i ∈ Finset.range m, p.2 a i
  let dom' : ℕ → Set (ℝ × (ℕ → ℕ → Completion X)) := fun m =>
    Icc (-(m : ℝ)) m ×ˢ univ.pi (fun _ => univ.pi (fun i => Kc s α j i))
  let M : ℕ → Set (Completion X) := fun m => comb' m '' dom' m
  have hιc : Continuous (ι j) := (Completion.continuous_coe X).comp hj
  have hM : ∀ m, IsCompact (M m) := by
    intro m
    refine (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_univ_pi fun i => hKc i)).image
      ?_
    refine (hιc.comp continuous_fst).add
      (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun i _ => ?_)
    exact (continuous_apply i).comp ((continuous_apply a).comp continuous_snd)
  have hMG : ∀ m, M m ⊆ (G : Set (Completion X)) := by
    rintro m _ ⟨p, hp, rfl⟩
    refine G.add_mem (ι_mem s α j htb A hα _) (G.sum_mem fun a _ => G.sum_mem fun i _ => ?_)
    exact Kc_subset s α j htb A hα i (hp.2 a (mem_univ _) i (mem_univ _))
  have hD : ∀ c : ℝ, Continuous fun (k : ℝ → T) (y : ℝ) => k (c * y) :=
    fun c => continuous_pi fun y => continuous_apply (c * y)
  have hprK : ∀ i, pr χ hχc '' Kc s α j i
      = (fun (k : ℝ → T) (y : ℝ) => k (α i * y)) '' KS s := by
    intro i
    have hE : IsCompact (closure (E '' Sset s)) := isCompact_KS s
    rw [Kc, KS, image_closure_of_isCompact (hKc i) (continuous_pr χ hχc).continuousOn,
      image_closure_of_isCompact hE (hD (α i)).continuousOn, image_image, image_image]
    refine congrArg closure (image_congr fun v _ => ?_)
    rw [pr_ι j χ hχc hχ]
    funext y
    simp only [E]
    congr 1
    ring
  have hprM : ∀ m, pr χ hχc '' M m = C s α m := by
    intro m
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have h : ∀ a i, ∃ k ∈ KS s, (fun y => k (α i * y)) = pr χ hχc (p.2 a i) := by
        intro a i
        have : pr χ hχc (p.2 a i) ∈ pr χ hχc '' Kc s α j i :=
          mem_image_of_mem _ (hp.2 a (mem_univ _) i (mem_univ _))
        rw [hprK] at this
        exact this
      choose k hk hke using h
      refine ⟨(p.1, k), ⟨hp.1, fun a _ i _ => hk a i⟩, ?_⟩
      funext y
      simp only [comb', comb, map_add, map_sum, pr_ι j χ hχc hχ, Pi.add_apply, Finset.sum_apply,
        ← hke]
    · rintro _ ⟨⟨t, k⟩, hp, rfl⟩
      have h : ∀ a i, ∃ w ∈ Kc s α j i, pr χ hχc w = fun y => k a i (α i * y) := by
        intro a i
        have : (fun y => k a i (α i * y)) ∈ pr χ hχc '' Kc s α j i := by
          rw [hprK]
          exact ⟨k a i, hp.2 a (mem_univ _) i (mem_univ _), rfl⟩
        exact this
      choose w hw hwe using h
      refine ⟨comb' m (t, w), ⟨(t, w), ⟨hp.1, fun a _ i _ => hw a i⟩, rfl⟩, ?_⟩
      funext y
      simp only [comb', comb, map_add, map_sum, pr_ι j χ hχc hχ, Pi.add_apply, Finset.sum_apply,
        hwe]
  have hsec : ∀ m, ∃ g : C s α m → Completion X, Continuous g ∧
      ∀ f, g f ∈ M m ∧ pr χ hχc (g f) = f.1 := by
    intro m
    have : CompactSpace (M m) := isCompact_iff_compactSpace.1 (hM m)
    let h : M m → C s α m := fun z => ⟨pr χ hχc z.1, by
      rw [← hprM m]
      exact mem_image_of_mem _ z.2⟩
    have hbij : Function.Bijective h := by
      refine ⟨fun z w e => Subtype.ext (hinj _ (hMG m z.2) _ (hMG m w.2)
        (congrArg Subtype.val e)), fun f => ?_⟩
      obtain ⟨z, hz, e⟩ : f.1 ∈ pr χ hχc '' M m := by
        rw [hprM m]
        exact f.2
      exact ⟨⟨z, hz⟩, Subtype.ext e⟩
    have hc : Continuous h :=
      ((continuous_pr χ hχc).comp continuous_subtype_val).subtype_mk _
    let H : M m ≃ₜ C s α m :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h hbij) hc
    exact ⟨fun f => (H.symm f).1, continuous_subtype_val.comp H.symm.continuous,
      fun f => ⟨(H.symm f).2, congrArg Subtype.val (H.apply_symm_apply f)⟩⟩
  choose g hgc hg using hsec
  choose n hn using fun x : Coh s α => exists_mem_C x
  let ψ : Coh s α → Completion X := fun x => g (n x) ⟨x.val, hn x⟩
  have hψpr : ∀ x, pr χ hχc (ψ x) = x.val := fun x => (hg _ _).2
  have hψG : ∀ x, ψ x ∈ G := fun x => hMG _ (hg _ _).1
  refine ⟨ψ, continuous_Coh.2 fun m => ?_, fun x => ?_⟩
  · have : ψ ∘ incl s α m = g m := funext fun f =>
      hinj _ (hψG _) _ (hMG m (hg m f).1) ((hψpr _).trans (hg m f).2.symm)
    rw [this]
    exact hgc m
  · refine hinj _ (hψG _) _ (ι_mem s α j htb A hα x) ?_
    rw [hψpr, pr_ι j χ hχc hχ, val_eC]

end Completion

/-- **The finest property.** Every group topology on the line between the Bohr and the Euclidean
topology for which the sets `α i • S` are totally bounded is coarser than `γ_A`. -/
theorem coarser_than_gammaA {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] (A : AddSubgroup ℝ) (hpos : ∀ n, 0 < s n)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0)) (hα : range α = (A : Set ℝ))
    (j : ℝ →+ X) (hj : Continuous j)
    (hB : ∀ y : ℝ, ∃ χ : X →+ T, Continuous χ ∧ ∀ x, χ (j x) = ((x * y : ℝ) : T))
    (htb : ∀ i, ∀ U ∈ 𝓝 (0 : X), ∃ F : Finset X, ∀ v ∈ Sset s, ∃ f ∈ F, j (α i * v) - f ∈ U) :
    ∀ O ∈ 𝓝 (0 : X), ∃ V ∈ 𝓝 (0 : Coh s α), ∀ x : ℝ, eC s α x ∈ V → j x ∈ O := by
  classical
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  have htb' : ∀ i, TotallyBounded ((fun v => j (α i * v)) '' Sset s) := by
    intro i d hd
    rw [uniformity_eq_comap_nhds_zero X] at hd
    obtain ⟨U, hU, hUd⟩ := mem_comap.1 hd
    have hneg : (fun u : X => -u) ⁻¹' U ∈ 𝓝 (0 : X) :=
      continuous_neg.continuousAt.preimage_mem_nhds (by rwa [neg_zero])
    obtain ⟨F, hF⟩ := htb i _ hneg
    refine ⟨F, F.finite_toSet, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨f, hfF, hf⟩ := hF v hv
    refine mem_iUnion₂.2 ⟨f, hfF, hUd ?_⟩
    show f - j (α i * v) ∈ U
    have : -(j (α i * v) - f) ∈ U := hf
    rwa [neg_sub] at this
  choose χ hχc hχ using hB
  have hs0 : ∀ k, s k ≠ 0 := fun k => (hpos k).ne'
  have hs : Tendsto (fun k => |s (k + 1)| / |s k|) atTop atTop := by
    have h : Tendsto (fun k => s k / s (k + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hq, Eventually.of_forall fun k => div_pos (hpos k) (hpos _)⟩
    refine h.inv_tendsto_nhdsGT_zero.congr fun k => ?_
    rw [Pi.inv_apply, inv_div, abs_of_pos (hpos _), abs_of_pos (hpos _)]
  obtain ⟨ψ, hψc, hψe⟩ := exists_map s α j htb' A hα χ hχ hs0 hs hj hχc
  intro O hO
  have hind : IsInducing (fun x : X => (x : Completion X)) :=
    (Completion.isUniformInducing_coe X).isInducing
  rw [hind.nhds_eq_comap, Completion.coe_zero] at hO
  obtain ⟨O', hO', hsub⟩ := mem_comap.1 hO
  have h0 : ψ 0 = 0 := by
    have h1 : eC s α 0 = 0 := val_injective (by rw [val_eC, E_zero, val_zero])
    rw [← h1, hψe, map_zero]
  refine ⟨ψ ⁻¹' O', hψc.continuousAt.preimage_mem_nhds (by rwa [h0]), fun x hx => hsub ?_⟩
  have h2 : ψ (eC s α x) ∈ O' := hx
  rwa [hψe] at h2

/-- The map `x ↦ e x` into `G_A`. -/
def eHom : ℝ →+ Coh s α :=
  AddMonoidHom.mk' (eC s α) fun x y => val_injective (by
    rw [val_add, val_eC, val_eC, val_eC, E_add])

lemma continuous_eHom : Continuous (eHom s α) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt |x|
  have hmem : Icc (-(m : ℝ)) m ∈ 𝓝 x :=
    Icc_mem_nhds (abs_lt.1 hm).1 (abs_lt.1 hm).2
  have hE : Continuous (E : ℝ → ℝ → T) := continuous_pi fun y =>
    (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_id.mul continuous_const)
  have hon : ContinuousOn (eHom s α) (Icc (-(m : ℝ)) m) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : (Icc (-(m : ℝ)) m).domRestrict (eHom s α)
        = incl s α m ∘ fun t : Icc (-(m : ℝ)) m =>
            ⟨E t.1, E_mem_C s α (abs_le.2 t.2)⟩ := rfl
    rw [h]
    exact (continuous_incl m).comp ((hE.comp continuous_subtype_val).subtype_mk _)
  exact hon.continuousAt hmem

/-- `γ_A` satisfies the three conditions of `coarser_than_gammaA`, and `G_A` is a topological
group. -/
theorem gammaA_admissible (A : AddSubgroup ℝ) (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0)) (hα : range α = (A : Set ℝ))
    (hA : A ≠ ⊥) :
    IsTopologicalAddGroup (Coh s α) ∧ Continuous (eHom s α) ∧
      (∀ y : ℝ, ∃ χ : Coh s α →+ T, Continuous χ ∧
        ∀ x, χ (eHom s α x) = ((x * y : ℝ) : T)) ∧
      ∀ i, ∀ U ∈ 𝓝 (0 : Coh s α), ∃ F : Finset (Coh s α),
        ∀ v ∈ Sset s, ∃ f ∈ F, eHom s α (α i * v) - f ∈ U := by
  classical
  have htg : IsTopologicalAddGroup (Coh s α) := by
    let ι' : Coh s α →+ C(Rnu s α, T) := AddMonoidHom.mk' toNu (fun a b => rfl)
    have hind : IsInducing ι' := (isEmbedding_Coh A hpos hmono hq hα hA).isInducing
    have h := isTopologicalAddGroup_induced ι'
    rw [hind.eq_induced]
    exact h
  refine ⟨htg, continuous_eHom s α, fun y => ?_, fun i U hU => ?_⟩
  · exact ⟨AddMonoidHom.mk' (fun g : Coh s α => g.val y) (fun a b => rfl),
      PVGFour.Duality.continuous_eval y, fun x => rfl⟩
  · have hmem : ∀ v ∈ Sset s, E (α i * v) ∈ C s α (i + 1) := by
      intro v hv
      have h := term_mem_C s α i (h := E v) (subset_closure (mem_image_of_mem _ hv))
      have e1 : (fun y => E v (α i * y)) = E (α i * v) := by
        funext y
        simp only [E]
        congr 1
        ring
      rwa [e1] at h
    let K : Set (Coh s α) := range (incl s α (i + 1))
    have hK : IsCompact K := by
      have : CompactSpace (C s α (i + 1)) := isCompact_iff_compactSpace.1 (isCompact_C s α _)
      exact isCompact_range (continuous_incl _)
    have hnb : ∀ f ∈ K, {g : Coh s α | g - f ∈ U} ∈ 𝓝 f := by
      intro f _
      exact (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
        (by simpa using hU)
    obtain ⟨F, -, hF⟩ := hK.elim_nhds_subcover _ hnb
    refine ⟨F, fun v hv => ?_⟩
    have hin : eHom s α (α i * v) ∈ K :=
      ⟨⟨E (α i * v), hmem v hv⟩, val_injective rfl⟩
    obtain ⟨f, hfF, hf⟩ := mem_iUnion₂.1 (hF hin)
    exact ⟨f, hfF, hf⟩

end Finest
end PVGFive
