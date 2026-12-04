import LeanCheck.PVGFourBogolyubov
import LeanCheck.PVGFourConverse
import LeanCheck.PVGFourDense

/-!
# PVGfour: pseudotopological vector groups on the line, and the join theorems

* `Pvg`: a pseudotopology on `ℝ` (axioms (P1)-(P3)) in which addition and every dilation are
  continuous. Filters are proper.
* `Pvg.Coarser ξ η`: `ξ` is coarser than `η`. `IsFinestCommonCoarsening ζ ξ η`: `ζ` is the finest
  PVG that is coarser than `ξ` and `η`.
* `bohr`, `euclid`, `ofIdeal I`: the Bohr and the Euclidean convergence, and the PVG of an ideal
  (a filter converges if it converges in the Bohr sense and has a member in the ideal).
  The ideals `Adm` satisfy the conditions of an admissible pair that contains `(-1, 1)`, except that
  properness (`ℝ ∉ I`) is not required: it is not used.
* `finest_eq_bohr_iff`: the finest PVG coarser than `ofIdeal I` and `ofIdeal J` is the Bohr
  convergence if and only if `ℝ = A + B` with `A ∈ I`, `B ∈ J`.
* `not_euclid_of_unbounded`: if `I` and `J` have a common unbounded member, some filter converges
  to `0` for both and not in the Euclidean sense.
-/

namespace PVGFour

open Filter Topology
open scoped Pointwise

/-- A pseudotopological vector group structure on the real line. -/
structure Pvg where
  /-- convergence of a (proper) filter to a point -/
  conv : Filter ℝ → ℝ → Prop
  p1 : ∀ x, conv (pure x) x
  p2 : ∀ F G x, G.NeBot → G ≤ F → conv F x → conv G x
  p3 : ∀ F x, F.NeBot → (∀ U : Ultrafilter ℝ, (U : Filter ℝ) ≤ F → conv U x) → conv F x
  add : ∀ F G x y, F.NeBot → G.NeBot → conv F x → conv G y → conv (F + G) (x + y)
  smul : ∀ a F x, F.NeBot → conv F x → conv (map (fun y => a * y) F) (a * x)

/-- `ξ` is coarser than `η`: what converges for `η` converges for `ξ`. -/
def Pvg.Coarser (ξ η : Pvg) : Prop := ∀ F x, F.NeBot → η.conv F x → ξ.conv F x

/-- `ζ` is the finest PVG that is coarser than `ξ` and `η`. -/
def IsFinestCommonCoarsening (ζ ξ η : Pvg) : Prop :=
  ζ.Coarser ξ ∧ ζ.Coarser η ∧ ∀ θ : Pvg, θ.Coarser ξ → θ.Coarser η → θ.Coarser ζ

/-! ### The Bohr and the Euclidean convergence -/

/-- The dilation of the compact group. -/
def dil (a : ℝ) (z : K) : K := fun t => z (a * t)

lemma e_mul (a x : ℝ) : e (a * x) = dil a (e x) := by
  funext t
  show ((a * x * t : ℝ) : AddCircle (1 : ℝ)) = ((x * (a * t) : ℝ) : AddCircle (1 : ℝ))
  congr 1
  ring

lemma continuous_dil (a : ℝ) : Continuous (dil a) :=
  continuous_pi fun t => continuous_apply (a * t)

/-- Convergence of the images in the compact group. -/
def BohrTo (F : Filter ℝ) (x : ℝ) : Prop := Tendsto e F (𝓝 (e x))

lemma bohrTo_pure (x : ℝ) : BohrTo (pure x) x := tendsto_pure_nhds e x

lemma bohrTo_mono {F G : Filter ℝ} {x : ℝ} (h : G ≤ F) (hF : BohrTo F x) : BohrTo G x :=
  Tendsto.mono_left hF h

lemma bohrTo_ultra {F : Filter ℝ} {x : ℝ}
    (h : ∀ U : Ultrafilter ℝ, (U : Filter ℝ) ≤ F → BohrTo U x) : BohrTo F x := by
  refine tendsto_iff_comap.2 (le_iff_ultrafilter.2 fun U hU => ?_)
  exact tendsto_iff_comap.1 (h U hU)

lemma bohrTo_add {F G : Filter ℝ} {x y : ℝ} (hF : BohrTo F x) (hG : BohrTo G y) :
    BohrTo (F + G) (x + y) := by
  show Tendsto e (F + G) (𝓝 (e (x + y)))
  rw [show F + G = map (fun p : ℝ × ℝ => p.1 + p.2) (F ×ˢ G) from (map_prod_eq_map₂ _ _ _).symm,
    tendsto_map'_iff, e_add]
  have h1 : Tendsto (fun p : ℝ × ℝ => e p.1) (F ×ˢ G) (𝓝 (e x)) := hF.comp tendsto_fst
  have h2 : Tendsto (fun p : ℝ × ℝ => e p.2) (F ×ˢ G) (𝓝 (e y)) := hG.comp tendsto_snd
  refine (h1.add h2).congr fun p => ?_
  simp only [Function.comp, e_add]

lemma bohrTo_smul (a : ℝ) {F : Filter ℝ} {x : ℝ} (hF : BohrTo F x) :
    BohrTo (map (fun y => a * y) F) (a * x) := by
  show Tendsto e (map (fun y => a * y) F) (𝓝 (e (a * x)))
  rw [tendsto_map'_iff, e_mul]
  refine (((continuous_dil a).tendsto _).comp hF).congr fun y => ?_
  simp only [Function.comp, e_mul]

/-- The Bohr convergence. -/
def bohr : Pvg where
  conv F x := BohrTo F x
  p1 := bohrTo_pure
  p2 _ _ _ _ h hF := bohrTo_mono h hF
  p3 _ _ _ h := bohrTo_ultra h
  add _ _ _ _ _ _ hF hG := bohrTo_add hF hG
  smul a _ _ _ hF := bohrTo_smul a hF

/-- The Euclidean convergence. -/
def euclid : Pvg where
  conv F x := F ≤ 𝓝 x
  p1 x := pure_le_nhds x
  p2 _ _ _ _ h hF := le_trans h hF
  p3 _ _ _ h := le_iff_ultrafilter.2 fun U hU => h U hU
  add F G x y _ _ hF hG := by
    show F + G ≤ 𝓝 (x + y)
    rw [show F + G = map (fun p : ℝ × ℝ => p.1 + p.2) (F ×ˢ G) from (map_prod_eq_map₂ _ _ _).symm]
    have h : Tendsto (fun p : ℝ × ℝ => p.1 + p.2) (𝓝 x ×ˢ 𝓝 y) (𝓝 (x + y)) := by
      rw [← nhds_prod_eq]
      exact continuous_add.tendsto (x, y)
    exact le_trans (map_mono (prod_mono hF hG)) h
  smul a F x _ hF := by
    show map (fun y => a * y) F ≤ 𝓝 (a * x)
    exact le_trans (map_mono hF) ((continuous_const_mul a).tendsto x)

/-! ### Ideals and their PVGs -/

/-- The conditions on an ideal (properness is not required). -/
structure Adm where
  I : Set (Set ℝ)
  mono : ∀ A B : Set ℝ, A ∈ I → B ⊆ A → B ∈ I
  union : ∀ A ∈ I, ∀ B ∈ I, A ∪ B ∈ I
  single : ∀ x : ℝ, {x} ∈ I
  sum : ∀ A ∈ I, ∀ B ∈ I, A + B ∈ I
  dilate : ∀ a : ℝ, ∀ A ∈ I, (fun x => a * x) '' A ∈ I
  unit : Set.Ioo (-1 : ℝ) 1 ∈ I

lemma Adm.empty (J : Adm) : (∅ : Set ℝ) ∈ J.I := J.mono _ _ (J.single 0) (Set.empty_subset _)

lemma Adm.translate (J : Adm) : ∀ A ∈ J.I, ∀ x : ℝ, (fun a => x + a) '' A ∈ J.I := by
  intro A hA x
  refine J.mono _ _ (J.sum _ (J.single x) _ hA) ?_
  rintro _ ⟨a, ha, rfl⟩
  exact Set.add_mem_add rfl ha

lemma Adm.neg (J : Adm) {A : Set ℝ} (hA : A ∈ J.I) : (fun x => (-1) * x) '' A ∈ J.I :=
  J.dilate (-1) A hA

lemma Adm.icc (J : Adm) : Set.Icc (-1 : ℝ) 1 ∈ J.I := by
  refine J.mono _ _ (J.dilate 2 _ J.unit) fun x hx => ?_
  refine ⟨x / 2, ⟨?_, ?_⟩, by ring⟩
  · linarith [hx.1]
  · linarith [hx.2]

/-- If all finer ultrafilters have a member in the ideal, so has the filter. -/
lemma Adm.mem_of_ultra (J : Adm) {F : Filter ℝ}
    (h : ∀ U : Ultrafilter ℝ, (U : Filter ℝ) ≤ F → ∃ A ∈ J.I, A ∈ (U : Filter ℝ)) :
    ∃ A ∈ J.I, A ∈ F := by
  classical
  by_contra hcon
  have hne : ∀ A : {A : Set ℝ // A ∈ J.I}, (F ⊓ 𝓟 A.1ᶜ).NeBot := by
    intro A
    refine inf_principal_neBot_iff.2 fun S hS => ?_
    have : ¬ S ⊆ A.1 := fun hsub => hcon ⟨A.1, A.2, mem_of_superset hS hsub⟩
    obtain ⟨x, hx, hxn⟩ := Set.not_subset.1 this
    exact ⟨x, hx, hxn⟩
  have : Nonempty {A : Set ℝ // A ∈ J.I} := ⟨⟨∅, J.empty⟩⟩
  have hdir : Directed (· ≥ ·) fun A : {A : Set ℝ // A ∈ J.I} => F ⊓ 𝓟 A.1ᶜ := by
    intro A B
    refine ⟨⟨A.1 ∪ B.1, J.union _ A.2 _ B.2⟩, ?_, ?_⟩
    · exact inf_le_inf_left _ (principal_mono.2 (Set.compl_subset_compl.2 Set.subset_union_left))
    · exact inf_le_inf_left _ (principal_mono.2 (Set.compl_subset_compl.2 Set.subset_union_right))
  have hinf := iInf_neBot_of_directed' hdir hne
  set U : Ultrafilter ℝ := Ultrafilter.of (⨅ A : {A : Set ℝ // A ∈ J.I}, F ⊓ 𝓟 A.1ᶜ) with hU
  have hle : ∀ A : {A : Set ℝ // A ∈ J.I}, (U : Filter ℝ) ≤ F ⊓ 𝓟 A.1ᶜ := fun A =>
    le_trans (Ultrafilter.of_le _) (iInf_le _ _)
  obtain ⟨A, hA, hAU⟩ := h U (le_trans (hle ⟨∅, J.empty⟩) inf_le_left)
  have hAc : Aᶜ ∈ (U : Filter ℝ) := le_principal_iff.1 (le_trans (hle ⟨A, hA⟩) inf_le_right)
  obtain ⟨x, hx1, hx2⟩ := Filter.nonempty_of_mem (inter_mem hAU hAc)
  exact hx2 hx1

/-- The PVG of an ideal: Bohr convergence together with a member in the ideal. -/
def ofIdeal (J : Adm) : Pvg where
  conv F x := BohrTo F x ∧ ∃ A ∈ J.I, A ∈ F
  p1 x := ⟨bohrTo_pure x, {x}, J.single x, rfl⟩
  p2 _ _ _ _ h hF := ⟨bohrTo_mono h hF.1, by
    obtain ⟨A, hA, hAF⟩ := hF.2
    exact ⟨A, hA, h hAF⟩⟩
  p3 _ _ _ h :=
    ⟨bohrTo_ultra fun U hU => (h U hU).1, J.mem_of_ultra fun U hU => (h U hU).2⟩
  add _ _ _ _ _ _ hF hG := by
    refine ⟨bohrTo_add hF.1 hG.1, ?_⟩
    obtain ⟨A, hA, hAF⟩ := hF.2
    obtain ⟨B, hB, hBG⟩ := hG.2
    exact ⟨A + B, J.sum _ hA _ hB, add_mem_add hAF hBG⟩
  smul a _ _ _ hF := by
    refine ⟨bohrTo_smul a hF.1, ?_⟩
    obtain ⟨A, hA, hAF⟩ := hF.2
    exact ⟨_, J.dilate a A hA, image_mem_map hAF⟩

/-! ### The join -/

/-- Lifting an ultrafilter that is finer than an image filter. -/
lemma ultra_lift {α β : Type*} (W : Ultrafilter β) (f : α → β) (F : Filter α)
    (h : (W : Filter β) ≤ map f F) :
    ∃ H : Ultrafilter α, (H : Filter α) ≤ F ∧ H.map f = W := by
  have hne : (F ⊓ comap f W).NeBot := by
    have h1 : map f (F ⊓ comap f W) = (W : Filter β) := by
      rw [Filter.push_pull, inf_eq_right.2 h]
    have h2 : (map f (F ⊓ comap f (W : Filter β))).NeBot := by
      rw [h1]
      exact W.neBot
    exact (map_neBot_iff f).1 h2
  refine ⟨Ultrafilter.of (F ⊓ comap f W), le_trans (Ultrafilter.of_le _) inf_le_left, ?_⟩
  refine Ultrafilter.coe_le_coe.1 ?_
  rw [Ultrafilter.coe_map]
  exact map_le_iff_le_comap.2 (le_trans (Ultrafilter.of_le _) inf_le_right)

/-- `U` splits at `x`. -/
def SplitsAt (I J : Adm) (U : Filter ℝ) (x : ℝ) : Prop :=
  ∃ F G : Filter ℝ, F.NeBot ∧ G.NeBot ∧ (ofIdeal I).conv F 0 ∧ (ofIdeal J).conv G 0 ∧
    U ≤ pure x + F + G

/-- The convergence in which every finer ultrafilter splits. It is a PVG. -/
def splitPvg (I J : Adm) : Pvg where
  conv F x := ∀ U : Ultrafilter ℝ, (U : Filter ℝ) ≤ F → SplitsAt I J U x
  p1 x U hU := by
    refine ⟨pure 0, pure 0, inferInstance, inferInstance, (ofIdeal I).p1 0, (ofIdeal J).p1 0, ?_⟩
    rw [pure_add_pure, pure_add_pure, add_zero, add_zero]
    exact hU
  p2 _ _ _ _ h hF U hU := hF U (le_trans hU h)
  p3 _ _ _ h U hU := h U hU U le_rfl
  add F G x y _ _ hF hG W hW := by
    have hW' : (W : Filter ℝ) ≤ map (fun p : ℝ × ℝ => p.1 + p.2) (F ×ˢ G) := by
      rwa [map_prod_eq_map₂]
    obtain ⟨H, hH, hHW⟩ := ultra_lift W _ _ hW'
    have hV : ((H.map Prod.fst : Ultrafilter ℝ) : Filter ℝ) ≤ F := by
      rw [Ultrafilter.coe_map]
      exact le_trans (map_mono hH) tendsto_fst
    have hV' : ((H.map Prod.snd : Ultrafilter ℝ) : Filter ℝ) ≤ G := by
      rw [Ultrafilter.coe_map]
      exact le_trans (map_mono hH) tendsto_snd
    obtain ⟨F1, G1, n1, m1, c1, d1, l1⟩ := hF _ hV
    obtain ⟨F2, G2, n2, m2, c2, d2, l2⟩ := hG _ hV'
    have := n1; have := n2; have := m1; have := m2
    refine ⟨F1 + F2, G1 + G2, inferInstance, inferInstance, ?_, ?_, ?_⟩
    · have := (ofIdeal I).add F1 F2 0 0 n1 n2 c1 c2
      rwa [add_zero] at this
    · have := (ofIdeal J).add G1 G2 0 0 m1 m2 d1 d2
      rwa [add_zero] at this
    have h1 : (W : Filter ℝ)
        ≤ ((H.map Prod.fst : Ultrafilter ℝ) : Filter ℝ)
          + ((H.map Prod.snd : Ultrafilter ℝ) : Filter ℝ) := by
      rw [← hHW, Ultrafilter.coe_map, Ultrafilter.coe_map, Ultrafilter.coe_map,
        show map Prod.fst (H : Filter (ℝ × ℝ)) + map Prod.snd (H : Filter (ℝ × ℝ))
          = map (fun p : ℝ × ℝ => p.1 + p.2)
            (map Prod.fst (H : Filter (ℝ × ℝ)) ×ˢ map Prod.snd (H : Filter (ℝ × ℝ)))
          from (map_prod_eq_map₂ _ _ _).symm]
      exact map_mono (le_prod.2 ⟨tendsto_map, tendsto_map⟩)
    refine le_trans h1 (le_trans (add_le_add l1 l2) (le_of_eq ?_))
    rw [← pure_add_pure]
    abel
  smul a F x _ hF W hW := by
    obtain ⟨V, hV, hVW⟩ := ultra_lift W _ _ hW
    obtain ⟨F1, G1, n1, m1, c1, d1, l1⟩ := hF V hV
    refine ⟨map (fun y => a * y) F1, map (fun y => a * y) G1, n1.map _, m1.map _, ?_, ?_, ?_⟩
    · have := (ofIdeal I).smul a F1 0 n1 c1
      rwa [mul_zero] at this
    · have := (ofIdeal J).smul a G1 0 m1 d1
      rwa [mul_zero] at this
    rw [← hVW, Ultrafilter.coe_map]
    refine le_trans (map_mono l1) (le_of_eq ?_)
    have hm : ∀ A B : Filter ℝ, map (fun y => a * y) (A + B)
        = map (fun y => a * y) A + map (fun y => a * y) B := fun A B =>
      Filter.map_add (AddMonoidHom.mulLeft a)
    rw [hm, hm, Filter.map_pure]

lemma map_add_const (U : Filter ℝ) (x : ℝ) : map (fun y => y + x) U = U + pure x := by
  rw [Filter.add_pure]

/-- The splitting convergence is coarser than the PVG of the first ideal. -/
lemma splitPvg_coarser_left (I J : Adm) : (splitPvg I J).Coarser (ofIdeal I) := by
  intro F x _ hF U hU
  have hUx : (ofIdeal I).conv U x := (ofIdeal I).p2 F U x U.neBot hU hF
  have h0 : (ofIdeal I).conv ((U : Filter ℝ) + pure (-x)) 0 := by
    have := (ofIdeal I).add U (pure (-x)) x (-x) U.neBot inferInstance hUx ((ofIdeal I).p1 (-x))
    rwa [add_neg_cancel] at this
  refine ⟨(U : Filter ℝ) + pure (-x), pure 0, inferInstance, inferInstance, h0,
    (ofIdeal J).p1 0, le_of_eq ?_⟩
  have h1 : (pure x : Filter ℝ) + pure (-x) = 0 := by
    rw [pure_add_pure, add_neg_cancel, pure_zero]
  have h2 : (pure (0 : ℝ) : Filter ℝ) = 0 := pure_zero
  rw [h2, add_zero, add_left_comm, h1, add_zero]

/-- The splitting convergence is coarser than the PVG of the second ideal. -/
lemma splitPvg_coarser_right (I J : Adm) : (splitPvg I J).Coarser (ofIdeal J) := by
  intro F x _ hF U hU
  have hUx : (ofIdeal J).conv U x := (ofIdeal J).p2 F U x U.neBot hU hF
  have h0 : (ofIdeal J).conv ((U : Filter ℝ) + pure (-x)) 0 := by
    have := (ofIdeal J).add U (pure (-x)) x (-x) U.neBot inferInstance hUx ((ofIdeal J).p1 (-x))
    rwa [add_neg_cancel] at this
  refine ⟨pure 0, (U : Filter ℝ) + pure (-x), inferInstance, inferInstance,
    (ofIdeal I).p1 0, h0, le_of_eq ?_⟩
  have h1 : (pure x : Filter ℝ) + pure (-x) = 0 := by
    rw [pure_add_pure, add_neg_cancel, pure_zero]
  have h2 : (pure (0 : ℝ) : Filter ℝ) = 0 := pure_zero
  rw [h2, add_zero, add_left_comm, h1, add_zero]

lemma bohr_coarser_ofIdeal (J : Adm) : bohr.Coarser (ofIdeal J) := fun _ _ _ h => h.1

/-- **The finest common coarsening is the Bohr convergence exactly when `ℝ = A + B`.** -/
theorem finest_eq_bohr_iff (I J : Adm) :
    IsFinestCommonCoarsening bohr (ofIdeal I) (ofIdeal J)
      ↔ ∃ A ∈ I.I, ∃ B ∈ J.I, ∀ x : ℝ, ∃ a ∈ A, ∃ b ∈ B, x = a + b := by
  constructor
  · intro h
    refine sum_of_splits I.I J.I I.empty J.empty I.union J.union I.translate fun U hU => ?_
    have h1 : (splitPvg I J).Coarser bohr :=
      h.2.2 _ (splitPvg_coarser_left I J) (splitPvg_coarser_right I J)
    have h2 : BohrTo U 0 := by
      show Tendsto e U (𝓝 (e 0))
      rwa [e_zero]
    obtain ⟨F, G, _, _, hF, hG, hle⟩ := h1 U 0 U.neBot h2 U le_rfl
    obtain ⟨A, hA, hAF⟩ := hF.2
    obtain ⟨B, hB, hBG⟩ := hG.2
    refine ⟨A, hA, B, hB, ?_⟩
    rw [pure_zero, zero_add] at hle
    have h3 : A + B ∈ (U : Filter ℝ) := hle (add_mem_add hAF hBG)
    refine mem_of_superset h3 ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨A, hA, B, hB, hAB⟩
    refine ⟨bohr_coarser_ofIdeal I, bohr_coarser_ofIdeal J, fun η hI hJ F x hne hF => ?_⟩
    refine η.p3 F x hne fun U hU => ?_
    have hUx : BohrTo U x := bohrTo_mono hU hF
    set U0 : Ultrafilter ℝ := U.map (fun y => y + (-x)) with hU0
    have hU00 : Tendsto e U0 (𝓝 0) := by
      have h1 := bohrTo_add hUx (bohrTo_pure (-x))
      rw [add_neg_cancel] at h1
      have h2 : (U0 : Filter ℝ) = (U : Filter ℝ) + pure (-x) := by
        rw [hU0, Ultrafilter.coe_map, map_add_const]
      show Tendsto e U0 (𝓝 0)
      rw [h2, ← e_zero]
      exact h1
    have hZ : ∀ m : ℤ, ∃ a ∈ A, ∃ b ∈ B, a + b = (m : ℝ) := by
      intro m
      obtain ⟨a, ha, b, hb, h⟩ := hAB m
      exact ⟨a, ha, b, hb, h.symm⟩
    obtain ⟨P, Q, hP, hQ, hPm, hQm, hsum⟩ := splits_unconditional A B hZ U0 hU00
    have hPI : (ofIdeal I).conv P 0 := by
      refine ⟨by show Tendsto e P (𝓝 (e 0)); rwa [e_zero], ?_⟩
      have h1 : A + A + (fun y => (-1) * y) '' A + (fun y => (-1) * y) '' A
          + Set.Icc (-1 : ℝ) 1 ∈ I.I :=
        I.sum _ (I.sum _ (I.sum _ (I.sum _ hA _ hA) _ (I.neg hA)) _ (I.neg hA)) _ I.icc
      refine ⟨_, h1, mem_of_superset hPm ?_⟩
      rintro s ⟨a1, h1, a2, h2, a3, h3, a4, h4, ρ, hρ, rfl⟩
      have e1 : a1 + a2 - a3 - a4 + ρ = a1 + a2 + (-1) * a3 + (-1) * a4 + ρ := by ring
      rw [e1]
      exact Set.add_mem_add (Set.add_mem_add (Set.add_mem_add (Set.add_mem_add h1 h2)
        ⟨a3, h3, rfl⟩) ⟨a4, h4, rfl⟩) (abs_le.1 hρ)
    have hQJ : (ofIdeal J).conv Q 0 := by
      refine ⟨by show Tendsto e Q (𝓝 (e 0)); rwa [e_zero], ?_⟩
      have h1 : B + B + (fun y => (-1) * y) '' B + (fun y => (-1) * y) '' B ∈ J.I :=
        J.sum _ (J.sum _ (J.sum _ hB _ hB) _ (J.neg hB)) _ (J.neg hB)
      refine ⟨_, h1, mem_of_superset hQm ?_⟩
      rintro s ⟨b1, h1, b2, h2, b3, h3, b4, h4, rfl⟩
      have e1 : b1 + b2 - b3 - b4 = b1 + b2 + (-1) * b3 + (-1) * b4 := by ring
      rw [e1]
      exact Set.add_mem_add (Set.add_mem_add (Set.add_mem_add h1 h2) ⟨b3, h3, rfl⟩) ⟨b4, h4, rfl⟩
    have hPQ : η.conv ((P : Filter ℝ) + (Q : Filter ℝ)) 0 := by
      have := η.add P Q 0 0 P.neBot Q.neBot (hI P 0 P.neBot hPI) (hJ Q 0 Q.neBot hQJ)
      rwa [add_zero] at this
    have hU0le : (U0 : Filter ℝ) ≤ (P : Filter ℝ) + (Q : Filter ℝ) := by
      refine le_map₂_iff.2 fun S hS T hT => ?_
      refine mem_of_superset (hsum S hS T hT) ?_
      rintro _ ⟨s, hs, t, ht, rfl⟩
      exact Set.add_mem_add hs ht
    have hηU0 : η.conv U0 0 := η.p2 _ _ _ U0.neBot hU0le hPQ
    have h5 := η.add U0 (pure x) 0 x U0.neBot inferInstance hηU0 (η.p1 x)
    rw [zero_add] at h5
    have h6 : (U0 : Filter ℝ) + pure x = (U : Filter ℝ) := by
      rw [← map_add_const, hU0, Ultrafilter.coe_map, map_map]
      have : (fun y => y + x) ∘ (fun y => y + (-x)) = (id : ℝ → ℝ) := by
        funext y
        simp
      rw [this, map_id]
    rwa [h6] at h5

/-! ### The common refinement -/

/-- A common unbounded member gives a filter that converges for both PVGs but not in the
Euclidean sense. -/
theorem not_euclid_of_unbounded (I J : Adm) (X : Set ℝ) (hI : X ∈ I.I) (hJ : X ∈ J.I)
    (hX : ∀ R : ℝ, ∃ x ∈ X, R < |x|) :
    ∃ F : Filter ℝ, F.NeBot ∧ (ofIdeal I).conv F 0 ∧ (ofIdeal J).conv F 0 ∧ ¬ euclid.conv F 0 := by
  classical
  -- an ultrafilter on `X` that contains no bounded set
  set G : ℕ → Filter ℝ := fun n => 𝓟 {x | x ∈ X ∧ (n : ℝ) < |x|} with hG
  have hne : ∀ n, (G n).NeBot := by
    intro n
    obtain ⟨x, hx, h⟩ := hX n
    exact principal_neBot_iff.2 ⟨x, hx, h⟩
  have hdir : Directed (· ≥ ·) G := by
    intro m n
    refine ⟨max m n, principal_mono.2 fun x hx => ⟨hx.1, ?_⟩,
      principal_mono.2 fun x hx => ⟨hx.1, ?_⟩⟩
    · exact lt_of_le_of_lt (by exact_mod_cast le_max_left m n) hx.2
    · exact lt_of_le_of_lt (by exact_mod_cast le_max_right m n) hx.2
  have hinf := iInf_neBot_of_directed' hdir hne
  set U : Ultrafilter ℝ := Ultrafilter.of (⨅ n, G n) with hU
  have hUn : ∀ n : ℕ, {x | x ∈ X ∧ (n : ℝ) < |x|} ∈ (U : Filter ℝ) := fun n =>
    le_principal_iff.1 (le_trans (Ultrafilter.of_le _) (iInf_le G n))
  obtain ⟨z, -, hz⟩ := isCompact_univ.ultrafilter_le_nhds (U.map e) (by simp)
  have hUz : Tendsto e U (𝓝 z) := hz
  set V : Ultrafilter ℝ := U.map (fun y => (-1) * y) with hV
  have hVz : Tendsto e V (𝓝 (dil (-1) z)) := by
    rw [hV, Ultrafilter.coe_map, tendsto_map'_iff]
    refine (((continuous_dil (-1)).tendsto z).comp hUz).congr fun y => ?_
    simp only [Function.comp, e_mul]
  have hzz : z + dil (-1) z = 0 := by
    have hhom : ∀ a b : ℝ, z (a + b) = z a + z b := by
      have hclosed : IsClosed {w : K | ∀ a b : ℝ, w (a + b) = w a + w b} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun a => isClosed_iInter fun b =>
          isClosed_eq (continuous_apply _) ((continuous_apply a).add (continuous_apply b))
      refine hclosed.mem_of_tendsto hUz (Eventually.of_forall fun y a b => ?_)
      show ((y * (a + b) : ℝ) : AddCircle (1 : ℝ))
        = ((y * a : ℝ) : AddCircle (1 : ℝ)) + ((y * b : ℝ) : AddCircle (1 : ℝ))
      rw [mul_add, AddCircle.coe_add]
    have h0 : z 0 = 0 := by
      have := hhom 0 0
      rw [add_zero] at this
      exact left_eq_add.1 this
    funext t
    show z t + z (-1 * t) = 0
    rw [neg_one_mul, ← hhom, add_neg_cancel, h0]
  set F : Filter ℝ := (U : Filter ℝ) + (V : Filter ℝ) with hF
  have hFne : F.NeBot := inferInstance
  have hFe : BohrTo F 0 := by
    show Tendsto e F (𝓝 (e 0))
    rw [e_zero, ← hzz, hF,
      show (U : Filter ℝ) + (V : Filter ℝ)
        = map (fun p : ℝ × ℝ => p.1 + p.2) ((U : Filter ℝ) ×ˢ (V : Filter ℝ))
        from (map_prod_eq_map₂ _ _ _).symm, tendsto_map'_iff]
    have h1 : Tendsto (fun p : ℝ × ℝ => e p.1) ((U : Filter ℝ) ×ˢ (V : Filter ℝ)) (𝓝 z) :=
      hUz.comp tendsto_fst
    have h2 : Tendsto (fun p : ℝ × ℝ => e p.2) ((U : Filter ℝ) ×ˢ (V : Filter ℝ))
        (𝓝 (dil (-1) z)) := hVz.comp tendsto_snd
    refine (h1.add h2).congr fun p => ?_
    simp only [Function.comp, e_add]
  have hXU : X ∈ (U : Filter ℝ) := mem_of_superset (hUn 0) fun x hx => hx.1
  have hXV : (fun y => (-1) * y) '' X ∈ (V : Filter ℝ) := by
    rw [hV, Ultrafilter.coe_map]
    exact image_mem_map hXU
  have hmem : X + (fun y => (-1) * y) '' X ∈ F := add_mem_add hXU hXV
  refine ⟨F, hFne, ⟨hFe, _, I.sum _ hI _ (I.neg hI), hmem⟩,
    ⟨hFe, _, J.sum _ hJ _ (J.neg hJ), hmem⟩, fun hE => ?_⟩
  -- `F` is not finer than the neighbourhoods of `0`
  have h1 : Set.Ioo (-1 : ℝ) 1 ∈ F := hE (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨S, hS, T, hT, hST⟩ := mem_map₂_iff.1 h1
  have hT' : (fun y => (-1) * y) ⁻¹' T ∈ (U : Filter ℝ) := by
    rw [hV, Ultrafilter.coe_map] at hT
    exact hT
  have hboth : S ∩ (fun y => (-1) * y) ⁻¹' T ∈ (U : Filter ℝ) := inter_mem hS hT'
  obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hboth
  obtain ⟨N, hN⟩ := exists_nat_gt (|x| + 1)
  obtain ⟨y, hy⟩ := Filter.nonempty_of_mem (inter_mem hboth (hUn N))
  have h2 : y + (-1) * x ∈ Set.Ioo (-1 : ℝ) 1 := hST (Set.mem_image2_of_mem hy.1.1 hx.2)
  have h3 : |y| < |x| + 1 := by
    have h4 : |y - x| < 1 := by
      refine abs_lt.2 ⟨?_, ?_⟩
      · linarith [h2.1]
      · linarith [h2.2]
    have h5 := abs_sub_abs_le_abs_sub y x
    linarith
  have h6 := hy.2.2
  linarith

end PVGFour

#print axioms PVGFour.finest_eq_bohr_iff
#print axioms PVGFour.not_euclid_of_unbounded
