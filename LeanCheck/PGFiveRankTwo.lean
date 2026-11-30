import Mathlib
import LeanCheck.PGFiveDense

/-!
# PGfive: a dense subgroup of the Bohr compactification of `ℤ²` with a strict inclusion (Lean check)

As in `PGFiveDense`, with the automorphism induced by `t ↦ (t₀ + N t₀ + 2 • N t₁, t₁ + N t₁)`.

* `dense_data` : `ℤ²` and `M` are dense, `M` is countable, and they meet only in `0`;
* `D_line` : the adherence of the first coordinate line is the set of the points with even second coordinate;
* `three_filters` : the three filters at `0` of the PG of `M` are different.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology Pointwise
open PG PG.BelowFive PG.DenseFive

namespace PG
namespace RankTwoFive

noncomputable def amap : (Fin 2 → UnitAddCircle) →+ (Fin 2 → UnitAddCircle) :=
  AddMonoidHom.mk' (fun t i => t i + N (t i) + if i = 0 then N (t 1) + N (t 1) else 0) (by
    intro s t
    funext i
    simp only [Pi.add_apply, map_add]
    split
    · abel
    · abel)

theorem amap_apply (t : Fin 2 → UnitAddCircle) (i : Fin 2) :
    amap t i = t i + N (t i) + if i = 0 then N (t 1) + N (t 1) else 0 := rfl

theorem amap0 (t : Fin 2 → UnitAddCircle) : amap t 0 = t 0 + N (t 0) + (N (t 1) + N (t 1)) := by
  rw [amap_apply, if_pos rfl]

theorem amap1 (t : Fin 2 → UnitAddCircle) : amap t 1 = t 1 + N (t 1) := by
  rw [amap_apply, if_neg one_ne_zero, add_zero]

theorem left_inverse : ∃ b : (Fin 2 → UnitAddCircle) →+ (Fin 2 → UnitAddCircle), ∀ t, b (amap t) = t := by
  obtain ⟨n, nint, nn, nN⟩ : ∃ n : ℝ →ₗ[ℚ] ℝ, (∀ j : ℤ, n j = 0) ∧ (∀ y, n (n y) = n y) ∧
      ∀ y : ℝ, N (y : UnitAddCircle) = ((n y : ℝ) : UnitAddCircle) :=
    ⟨nR, nR_int, nR_nR, N_coe⟩
  let B : (Fin 2 → ℝ) →+ (Fin 2 → ℝ) := AddMonoidHom.mk' (fun y i =>
      y i - n (y i) + (2 : ℚ)⁻¹ • (n (y i) - if i = 0 then n (y 1) else 0)) (by
    intro y z
    funext i
    simp only [Pi.add_apply, map_add, Rat.smul_def]
    split
    · ring
    · ring)
  let c : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x i => if i = 0 then n (x 1) + n (x 1) else 0
  let A : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i => x i + n (x i) + c x i
  have nc : ∀ x i, n (c x i) = c x i := by
    intro x i
    simp only [c]
    split
    · rw [map_add, nn]
    · exact map_zero n
  have nA : ∀ x i, n (A x i) = n (x i) + n (x i) + c x i := by
    intro x i
    simp only [A]
    rw [map_add, map_add, nn, nc]
  have c1 : ∀ x, c x 1 = 0 := fun x => if_neg one_ne_zero
  have BA : ∀ x, B (A x) = x := by
    intro x
    funext i
    show A x i - n (A x i) + (2 : ℚ)⁻¹ • (n (A x i) - if i = 0 then n (A x 1) else 0) = x i
    have h1 : (if i = 0 then n (A x 1) else 0) = c x i := by
      simp only [c]
      split
      · rw [nA, c1, add_zero]
      · rfl
    rw [h1, nA, add_sub_cancel_right]
    simp only [A, Rat.smul_def]
    push_cast
    ring
  have Bint : ∀ j : Fin 2 → ℤ, B (fun i => (j i : ℝ)) = fun i => (j i : ℝ) := by
    intro j
    funext i
    show (j i : ℝ) - n (j i : ℝ) + (2 : ℚ)⁻¹ • (n (j i : ℝ) - if i = 0 then n (j 1 : ℝ) else 0) = (j i : ℝ)
    simp only [nint, ite_self, sub_self, smul_zero, sub_zero, add_zero]
  let π : (Fin 2 → ℝ) →+ (Fin 2 → UnitAddCircle) :=
    AddMonoidHom.mk' (fun x i => (x i : UnitAddCircle)) (fun _ _ => rfl)
  have πs : Function.Surjective π := by
    intro t
    choose x hx using fun i => QuotientAddGroup.mk_surjective (t i)
    exact ⟨x, funext hx⟩
  have ker : π.ker ≤ (π.comp B).ker := by
    intro x hx
    have h1 : ∀ i, ∃ j : ℤ, x i = j := by
      intro i
      obtain ⟨j, hj⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 (congrFun hx i)
      exact ⟨j, by rw [← hj, zsmul_eq_mul, mul_one]⟩
    choose j hj using h1
    have h2 : x = fun i => (j i : ℝ) := funext hj
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, h2, Bint, ← h2]
    exact hx
  let b : (Fin 2 → UnitAddCircle) →+ (Fin 2 → UnitAddCircle) := π.liftOfSurjective πs ⟨π.comp B, ker⟩
  have bπ : ∀ x, b (π x) = π (B x) := fun x => π.liftOfRightInverse_comp_apply _ _ ⟨π.comp B, ker⟩ x
  refine ⟨b, fun t => ?_⟩
  obtain ⟨x, rfl⟩ := πs t
  have h1 : amap (π x) = π (A x) := by
    funext i
    have e : ∀ j, π x j = ((x j : ℝ) : UnitAddCircle) := fun _ => rfl
    have e2 : π (A x) i = ((A x i : ℝ) : UnitAddCircle) := rfl
    rw [amap_apply, e2, e, e, nN, nN]
    simp only [A, c]
    split
    · rw [AddCircle.coe_add, AddCircle.coe_add, AddCircle.coe_add]
    · rw [add_zero, add_zero, AddCircle.coe_add]
  rw [h1, bπ, BA]

noncomputable def alpha : bZd (Fin 2) →+ bZd (Fin 2) where
  toFun f := ⟨fun t => (f : (Fin 2 → UnitAddCircle) → UnitAddCircle) (amap t), fun s t => by
    show (f : (Fin 2 → UnitAddCircle) → UnitAddCircle) (amap (s + t)) = _
    rw [map_add]
    exact f.2 _ _⟩
  map_zero' := Subtype.ext (funext fun _ => rfl)
  map_add' _ _ := Subtype.ext (funext fun _ => rfl)

theorem alpha_cont : Continuous alpha := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_pi fun t => (continuous_apply (amap t)).comp continuous_subtype_val

theorem alpha_surj : Function.Surjective alpha := by
  obtain ⟨b, hb⟩ := left_inverse
  intro f
  refine ⟨⟨fun t => (f : (Fin 2 → UnitAddCircle) → UnitAddCircle) (b t), fun s t => by
    show (f : (Fin 2 → UnitAddCircle) → UnitAddCircle) (b (s + t)) = _
    rw [map_add]
    exact f.2 _ _⟩, Subtype.ext (funext fun t => ?_)⟩
  show (f : (Fin 2 → UnitAddCircle) → UnitAddCircle) (b (amap t)) = _
  rw [hb]

noncomputable def M : AddSubgroup (bZd (Fin 2)) := (alpha.comp cmap).range

theorem alpha_single0 (m : Fin 2 → ℤ) (x : UnitAddCircle) :
    (alpha (cmap m) : bZd (Fin 2)).1 (Pi.single 0 x) = m 0 • x + m 0 • N x := by
  show ∑ i, m i • amap (Pi.single 0 x) i = _
  rw [Fin.sum_univ_two, amap0, amap1]
  simp [smul_add]

theorem alpha_single1 (m : Fin 2 → ℤ) (x : UnitAddCircle) :
    (alpha (cmap m) : bZd (Fin 2)).1 (Pi.single 1 x) = m 1 • x + (2 * m 0 + m 1) • N x := by
  show ∑ i, m i • amap (Pi.single 1 x) i = _
  rw [Fin.sum_univ_two, amap0, amap1]
  have h0 : (Pi.single 1 x : Fin 2 → UnitAddCircle) 0 = 0 := by simp
  have h1 : (Pi.single 1 x : Fin 2 → UnitAddCircle) 1 = x := by simp
  rw [h0, h1]
  simp only [map_zero, zero_add, add_zero, smul_add, add_smul, two_mul]
  abel

theorem diff0 (g m : Fin 2 → ℤ) (x : UnitAddCircle) :
    (cmap g - alpha (cmap m) : bZd (Fin 2)).1 (Pi.single 0 x) = (g 0 - m 0) • x + (-(m 0)) • N x := by
  show (cmap g).1 (Pi.single 0 x) - (alpha (cmap m)).1 (Pi.single 0 x) = _
  rw [alpha_single0, cmap_single, sub_smul, neg_smul]
  abel

theorem diff1 (g m : Fin 2 → ℤ) (x : UnitAddCircle) :
    (cmap g - alpha (cmap m) : bZd (Fin 2)).1 (Pi.single 1 x)
      = (g 1 - m 1) • x + (-(2 * m 0 + m 1)) • N x := by
  show (cmap g).1 (Pi.single 1 x) - (alpha (cmap m)).1 (Pi.single 1 x) = _
  rw [alpha_single1, cmap_single, sub_smul, neg_smul]
  abel

theorem dense_data : DenseRange (cmap (ι := Fin 2)) ∧ (M : Set (bZd (Fin 2))).Countable ∧
    Dense (M : Set (bZd (Fin 2))) ∧ ∀ g : Fin 2 → ℤ, cmap g ∈ M → g = 0 := by
  refine ⟨dense_c, countable_range _, alpha_surj.denseRange.comp dense_c alpha_cont, fun g hg => ?_⟩
  obtain ⟨m, hm⟩ := hg
  have h1 : cmap g - alpha (cmap m) = 0 := sub_eq_zero.2 hm.symm
  have h2 : g 0 - m 0 = 0 ∧ -(m 0) = 0 := coeffs _ _ fun x => by
    rw [← diff0, h1]
    rfl
  have h3 : g 1 - m 1 = 0 ∧ -(2 * m 0 + m 1) = 0 := coeffs _ _ fun x => by
    rw [← diff1, h1]
    rfl
  funext i
  fin_cases i
  · show g 0 = 0
    omega
  · show g 1 = 0
    omega

/-! ### The adherence -/

def D (A : Set (Fin 2 → ℤ)) : Set (Fin 2 → ℤ) := {g | ∃ m ∈ M, cmap g - m ∈ closure (cmap '' A)}

theorem D_line : D (H {0}) = {g | Even (g 1)} := by
  have key : ∀ g m : Fin 2 → ℤ, cmap g - alpha (cmap m) ∈ closure (cmap '' H {0})
      ↔ g 1 = m 1 ∧ 2 * m 0 + m 1 = 0 := by
    intro g m
    rw [mem_closure_H]
    constructor
    · intro h
      have h1 := coeffs _ _ fun x => (diff1 g m x).symm.trans (h 1 (by simp) x)
      exact ⟨by omega, by omega⟩
    · intro h j hj x
      have hj1 : j = 1 := by
        fin_cases j
        · exact absurd rfl hj
        · rfl
      rw [hj1, diff1, h.1, h.2, sub_self, zero_smul, neg_zero, zero_smul, add_zero]
  ext g
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, h⟩
    have h1 := (key g m).1 h
    exact ⟨-(m 0), by omega⟩
  · rintro ⟨k, hk⟩
    refine ⟨alpha (cmap ![-k, g 1]), ⟨_, rfl⟩, (key g _).2 ⟨rfl, ?_⟩⟩
    show 2 * (-k) + g 1 = 0
    omega

theorem D_translate (x : Fin 2 → ℤ) (A : Set (Fin 2 → ℤ)) (g : Fin 2 → ℤ) (h : g ∈ D A) :
    x + g ∈ D ((fun a => x + a) '' A) := by
  obtain ⟨m, hm, h1⟩ := h
  refine ⟨m, hm, ?_⟩
  have hc : Continuous fun f : bZd (Fin 2) => cmap x + f := continuous_const.add continuous_id
  have h2 := image_closure_subset_closure_image hc (mem_image_of_mem _ h1)
  have h3 : cmap (x + g) - m = cmap x + (cmap g - m) := by rw [map_add, add_sub_assoc]
  rw [h3]
  refine closure_mono ?_ h2
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  exact ⟨x + a, ⟨a, ha, rfl⟩, map_add cmap x a⟩

theorem D_mono {A B : Set (Fin 2 → ℤ)} (h : A ⊆ B) : D A ⊆ D B :=
  fun _ ⟨m, hm, h1⟩ => ⟨m, hm, closure_mono (image_mono h) h1⟩

/-- Half of `-N`. -/
noncomputable def half : UnitAddCircle →+ UnitAddCircle :=
  QuotientAddGroup.map _ _ (AddMonoidHom.mk' (fun y => (-(2 : ℚ)⁻¹) • nR y) (fun y z => by
    rw [map_add, smul_add])) (by
    intro y hy
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 hy
    have h1 : y = (j : ℝ) := by rw [← hj, zsmul_eq_mul, mul_one]
    rw [AddSubgroup.mem_comap]
    show (-(2 : ℚ)⁻¹) • nR y ∈ _
    rw [h1, nR_int, smul_zero]
    exact zero_mem _)

theorem half_half (x : UnitAddCircle) : half x + half x = -N x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    show (((-(2 : ℚ)⁻¹) • nR y : ℝ) : UnitAddCircle) + (((-(2 : ℚ)⁻¹) • nR y : ℝ) : UnitAddCircle)
      = -((nR y : ℝ) : UnitAddCircle)
    rw [← AddCircle.coe_add, ← AddCircle.coe_neg]
    congr 1
    rw [Rat.smul_def]
    push_cast
    ring

/-- The point `(0, ±1)` belongs to the adherence of the points with even second coordinate. -/
theorem mem_D_even (s : ℤ) (hs : s = 1 ∨ s = -1) : (![0, s] : Fin 2 → ℤ) ∈ D {g | Even (g 1)} := by
  refine ⟨alpha (cmap ![0, s]), ⟨_, rfl⟩, ?_⟩
  set ψ : PG.OneBohrFive.bZ := ⟨fun x => s • half x, fun x y => by
    show s • half (x + y) = s • half x + s • half y
    rw [map_add, smul_add]⟩ with hψ
  have hc : Continuous fun z : PG.OneBohrFive.bZ => glue (Pi.single (1 : Fin 2) (z + z)) := by
    refine glue_cont.comp (continuous_pi fun i => ?_)
    by_cases hi : i = 1
    · subst hi
      simp only [Pi.single_eq_same]
      exact continuous_id.add continuous_id
    · simp only [Pi.single_eq_of_ne hi]
      exact continuous_const
  have h1 := image_closure_subset_closure_image hc (mem_image_of_mem _ (PG.OneBohrFive.dense_e ψ))
  have h2 : cmap ![0, s] - alpha (cmap ![0, s]) = glue (Pi.single (1 : Fin 2) (ψ + ψ)) := by
    refine Subtype.ext (funext fun t => ?_)
    show (∑ i, (![0, s] : Fin 2 → ℤ) i • t i) - ∑ i, (![0, s] : Fin 2 → ℤ) i • amap t i
      = ∑ i, ((Pi.single (1 : Fin 2) (ψ + ψ) : Fin 2 → PG.OneBohrFive.bZ) i).1 (t i)
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, amap0, amap1]
    have h0 : ((Pi.single (1 : Fin 2) (ψ + ψ) : Fin 2 → PG.OneBohrFive.bZ) 0).1 (t 0) = 0 := by
      rw [Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      rfl
    have h3 : ((Pi.single (1 : Fin 2) (ψ + ψ) : Fin 2 → PG.OneBohrFive.bZ) 1).1 (t 1)
        = s • half (t 1) + s • half (t 1) := by
      rw [Pi.single_eq_same]
      rfl
    rw [h0, h3, ← smul_add, half_half]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_smul, zero_add,
      smul_add, smul_neg]
    abel
  rw [h2]
  refine closure_mono ?_ h1
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  refine ⟨Pi.single 1 (k + k), ?_, ?_⟩
  · show Even ((Pi.single 1 (k + k) : Fin 2 → ℤ) 1)
    rw [Pi.single_eq_same]
    exact ⟨k, rfl⟩
  · rw [← glue_e]
    congr 1
    funext i
    by_cases hi : i = 1
    · subst hi
      rw [Pi.single_eq_same, Pi.single_eq_same, map_add]
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, map_zero]

theorem closed_of_open {U : Set (Fin 2 → ℤ)} (hU : IsOpenMod (Cm cmap M) U) : D Uᶜ ⊆ Uᶜ := by
  rintro g ⟨m, hm, h⟩ hgU
  have hne : (comap cmap (𝓝 (cmap g - m)) ⊓ 𝓟 Uᶜ).NeBot := by
    refine inf_principal_neBot_iff.2 fun V hV => ?_
    obtain ⟨W, hW, hWV⟩ := mem_comap.1 hV
    obtain ⟨_, hzW, y, hy, rfl⟩ := mem_closure_iff_nhds.1 h W hW
    exact ⟨y, hWV hzW, hy⟩
  haveI := hne
  set r : Ultrafilter (Fin 2 → ℤ) := Ultrafilter.of (comap cmap (𝓝 (cmap g - m)) ⊓ 𝓟 Uᶜ) with hr
  have h1 : lam cmap r = cmap g - m :=
    lam_eq cmap (tendsto_comap.mono_left (le_trans (Ultrafilter.of_le _) inf_le_left))
  have h2 : Uᶜ ∈ r := Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self _))
  have h3 : conv (Cm cmap M) (r : Filter (Fin 2 → ℤ)) g := by
    refine ⟨r.neBot.map _, fun s hs => ?_⟩
    have hs' : s = r.map (fun y => y - g) := Ultrafilter.coe_le_coe.1 (by rwa [Ultrafilter.coe_map])
    have h4 : lam cmap s = -m := by
      refine lam_eq cmap ?_
      rw [hs', Ultrafilter.coe_map, tendsto_map'_iff]
      have he : ((cmap : (Fin 2 → ℤ) →+ bZd (Fin 2)) ∘ fun y => y - g) = fun y => cmap y - cmap g := by
        funext y
        simp
      rw [he]
      have h5 := (tendsto_lam cmap r).sub_const (cmap g)
      rwa [h1, sub_sub_cancel_left] at h5
    rw [h4]
    exact M.neg_mem hm
  exact (Ultrafilter.compl_mem_iff_notMem.1 h2) (hU g hgU _ r.neBot h3)

theorem vicinity_of_notMem {A : Set (Fin 2 → ℤ)} (h : (0 : Fin 2 → ℤ) ∉ D A) : Aᶜ ∈ sSup (Cm cmap M) := by
  refine mem_sSup.2 fun F hF => Filter.mem_iff_ultrafilter.2 fun r hr => ?_
  refine Ultrafilter.compl_mem_iff_notMem.2 fun hA => h ?_
  have h1 : lam cmap r ∈ M := hF.2 r hr
  have h2 : lam cmap r ∈ closure (cmap '' A) :=
    mem_closure_of_tendsto (tendsto_lam cmap r) (Filter.mem_of_superset hA fun y hy => ⟨y, hy, rfl⟩)
  refine ⟨-lam cmap r, M.neg_mem h1, ?_⟩
  rwa [map_zero, zero_sub, neg_neg]

theorem three_filters :
    (∃ A ∈ sSup (Cm cmap M), ∀ O ⊆ A, (0 : Fin 2 → ℤ) ∈ O → ¬ IsOpenMod (Cm cmap M) O) ∧
    (∃ O : Set (Fin 2 → ℤ), IsOpenMod (Cm cmap M) O ∧ (0 : Fin 2 → ℤ) ∈ O ∧
      O ∉ @nhds (Fin 2 → ℤ) (quo cmap M.topologicalClosure) 0) := by
  obtain ⟨_, _, hd, hG⟩ := dense_data
  obtain ⟨x, hx⟩ : ∃ x : Fin 2 → ℤ, x = ![0, 1] := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Set (Fin 2 → ℤ), A = (fun a => x + a) '' H {0} := ⟨_, rfl⟩
  have h0 : (0 : Fin 2 → ℤ) ∉ D A := by
    intro h
    have h1 := D_translate (-x) A 0 h
    have h2 : (fun a => -x + a) '' A = H {0} := by
      rw [hA, image_image]
      simp
    rw [h2, add_zero, D_line] at h1
    have h3 : Even ((-x) 1) := h1
    rw [hx] at h3
    exact absurd h3 (by decide)
  have h00 : (0 : Fin 2 → ℤ) ∈ D (D A) := by
    have h1 : (fun a => x + a) '' {g | Even (g 1)} ⊆ D A := by
      rintro _ ⟨a, ha, rfl⟩
      rw [hA]
      refine D_translate x (H {0}) a ?_
      rwa [D_line]
    have h2 := D_translate x _ _ (mem_D_even (-1) (Or.inr rfl))
    have h3 : x + ![0, -1] = 0 := by
      rw [hx]
      funext i
      fin_cases i <;> rfl
    rw [h3] at h2
    exact D_mono h1 h2
  constructor
  · refine ⟨Aᶜ, vicinity_of_notMem h0, fun O hO h0O hopen => ?_⟩
    have h1 : A ⊆ Oᶜ := fun a ha haO => hO haO ha
    have h2 : D (D A) ⊆ Oᶜ :=
      (D_mono ((D_mono h1).trans (closed_of_open hopen))).trans (closed_of_open hopen)
    exact h2 h00 h0O
  · have hne : (![1, 0] : Fin 2 → ℤ) ≠ 0 := by
      intro h
      have := congrFun h 0
      simp at this
    have hcl : cmap (![1, 0] : Fin 2 → ℤ) ∈ M.topologicalClosure := by
      rw [← SetLike.mem_coe, AddSubgroup.topologicalClosure_coe]
      exact hd _
    exact PG.NonMetricFive.first_strict_kernel cmap M hG _ hne hcl

end RankTwoFive
end PG
