import Mathlib
import LeanCheck.PGFiveOneBohr

/-!
# PGfive: dense subgroups of the Bohr compactification of `ℤ^d` (Lean check)

`bZd ι` is the group of all additive maps from the torus `ι → ℝ/ℤ` (taken discrete) to `ℝ/ℤ`, with pointwise
convergence; `cmap g` is `t ↦ ∑ i, g i • t i`.  For a permutation `p` of the finite set `ι`, `M` is the image of `ℤ^ι`
under the automorphism of `bZd ι` induced by `t ↦ (t i + 2 • N (t (p i)))`, where `N` keeps the part of a point which is
not rational.

* `dense_data` : `ℤ^ι` and `M` are dense and countable, and they meet only in `0`;
* `D_coord` : for the adherence `D`, and `H J` the elements supported in `J`, `D (H J) = H (J ∪ p⁻¹ J)`;
* `three_filters` : for `ι = Fin 3` and the cycle, the three filters at `0` of the PG of `M` are different.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology Pointwise
open PG PG.BelowFive

namespace PG
namespace DenseFive

/-! ### The part of a point of the circle which is not rational -/

theorem exists_N : ∃ n : ℝ →ₗ[ℚ] ℝ, (∀ j : ℤ, n j = 0) ∧ (∀ q : ℚ, n q = 0) ∧ (∀ y, n (n y) = n y) ∧
    (∀ y, ∃ q : ℚ, n y = y - q) := by
  set Q : Submodule ℚ ℝ := Submodule.span ℚ {(1 : ℝ)} with hQ
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective Q.subtype Q.ker_subtype
  have Pfix : ∀ y ∈ Q, (P y : ℝ) = y := fun y hy =>
    congrArg Subtype.val (LinearMap.congr_fun hP ⟨y, hy⟩)
  have ratQ : ∀ q : ℚ, (q : ℝ) ∈ Q := fun q =>
    Submodule.mem_span_singleton.2 ⟨q, by rw [Rat.smul_def, mul_one]⟩
  set n : ℝ →ₗ[ℚ] ℝ := LinearMap.id - Q.subtype.comp P with hn
  have app : ∀ y, n y = y - (P y : ℝ) := fun _ => rfl
  have nQ : ∀ y ∈ Q, n y = 0 := fun y hy => by rw [app, Pfix y hy, sub_self]
  have nrat : ∀ q : ℚ, n q = 0 := fun q => nQ _ (ratQ q)
  refine ⟨n, fun j => ?_, nrat, fun y => ?_, fun y => ?_⟩
  · have := nrat j
    rwa [Rat.cast_intCast] at this
  · rw [app y, map_sub, nQ _ (P y).2, sub_zero, app]
  · obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 (P y).2
    rw [Rat.smul_def, mul_one] at hq
    exact ⟨q, by rw [app, hq]⟩

noncomputable def nR : ℝ →ₗ[ℚ] ℝ := exists_N.choose

theorem nR_int (j : ℤ) : nR j = 0 := exists_N.choose_spec.1 j
theorem nR_rat (q : ℚ) : nR q = 0 := exists_N.choose_spec.2.1 q
theorem nR_nR (y : ℝ) : nR (nR y) = nR y := exists_N.choose_spec.2.2.1 y
theorem nR_sub (y : ℝ) : ∃ q : ℚ, nR y = y - q := exists_N.choose_spec.2.2.2 y

theorem keep : AddSubgroup.zmultiples (1 : ℝ) ≤ (AddSubgroup.zmultiples (1 : ℝ)).comap nR.toAddMonoidHom := by
  intro y hy
  obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 hy
  have h1 : y = (j : ℝ) := by rw [← hj, zsmul_eq_mul, mul_one]
  rw [AddSubgroup.mem_comap]
  show nR y ∈ _
  rw [h1, nR_int]
  exact zero_mem _

/-- The map of the circle. -/
noncomputable def N : UnitAddCircle →+ UnitAddCircle := QuotientAddGroup.map _ _ nR.toAddMonoidHom keep

theorem N_coe (y : ℝ) : N (y : UnitAddCircle) = ((nR y : ℝ) : UnitAddCircle) := rfl

theorem coeffs (k l : ℤ) (h : ∀ x : UnitAddCircle, k • x + l • N x = 0) : k = 0 ∧ l = 0 := by
  have hk : k = 0 := by
    refine PG.OneBohrFive.small k ?_
    set y : ℝ := ((k.natAbs : ℝ) + 1)⁻¹ with hy
    have h1 : nR y = 0 := by
      have h2 : y = (((((k.natAbs : ℚ) + 1)⁻¹ : ℚ)) : ℝ) := by
        rw [hy]
        push_cast
        rfl
      rw [h2, nR_rat]
    have h3 := h (y : UnitAddCircle)
    rwa [N_coe, h1, AddCircle.coe_zero, smul_zero, add_zero] at h3
  refine ⟨hk, ?_⟩
  by_contra hl
  have h1 := h ((Real.sqrt 2 : ℝ) : UnitAddCircle)
  rw [hk, zero_smul, zero_add, N_coe, ← AddCircle.coe_zsmul] at h1
  obtain ⟨j, hj⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h1
  rw [zsmul_eq_mul, mul_one, zsmul_eq_mul] at hj
  obtain ⟨q, hq⟩ := nR_sub (Real.sqrt 2)
  have irr : Irrational (nR (Real.sqrt 2)) := hq ▸ irrational_sqrt_two.sub_ratCast q
  exact (irr.intCast_mul hl).ne_int j hj.symm

/-! ### The compactification -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev bZd (ι : Type) : Type := PG.BohrFive.dual (ι → UnitAddCircle)

instance : CompactSpace (bZd ι) := isCompact_iff_compactSpace.1 PG.BohrFive.dual_closed.isCompact

/-- The canonical map of `ℤ^ι`. -/
def cmap : (ι → ℤ) →+ bZd ι where
  toFun g := ⟨fun t => ∑ i, g i • t i, fun s t => by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]⟩
  map_zero' := by
    refine Subtype.ext (funext fun t => ?_)
    show ∑ i, (0 : ι → ℤ) i • t i = 0
    simp
  map_add' a b := by
    refine Subtype.ext (funext fun t => ?_)
    show ∑ i, (a + b) i • t i = ∑ i, a i • t i + ∑ i, b i • t i
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- A point of `bZd` from its coordinates. -/
def glue (f : ι → PG.OneBohrFive.bZ) : bZd ι :=
  ⟨fun t => ∑ i, (f i : UnitAddCircle → UnitAddCircle) (t i), fun s t => by
    show ∑ i, (f i : UnitAddCircle → UnitAddCircle) (s i + t i) = _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (f i).2 _ _⟩

theorem glue_cont : Continuous (glue (ι := ι)) := by
  refine Continuous.subtype_mk (continuous_pi fun t => continuous_finsetSum _ fun i _ => ?_) _
  exact (continuous_apply (t i)).comp (continuous_subtype_val.comp (continuous_apply i))

/-- The coordinate `j` of a point of `bZd`. -/
def coord (f : bZd ι) (j : ι) : PG.OneBohrFive.bZ :=
  ⟨fun x => (f : (ι → UnitAddCircle) → UnitAddCircle) (Pi.single j x), fun x y => by
    show (f : (ι → UnitAddCircle) → UnitAddCircle) (Pi.single j (x + y)) = _
    rw [Pi.single_add]
    exact f.2 _ _⟩

theorem glue_coord (f : bZd ι) : glue (coord f) = f := by
  refine Subtype.ext (funext fun t => ?_)
  let φ : (ι → UnitAddCircle) →+ UnitAddCircle := AddMonoidHom.mk' (f : (ι → UnitAddCircle) → UnitAddCircle) f.2
  show ∑ i, φ (Pi.single i (t i)) = φ t
  rw [← map_sum, Finset.univ_sum_single]

theorem glue_e (g : ι → ℤ) : glue (fun i => PG.OneBohrFive.e (g i)) = cmap g :=
  Subtype.ext (funext fun _ => rfl)

theorem cmap_single (g : ι → ℤ) (j : ι) (x : UnitAddCircle) :
    (cmap g : (ι → UnitAddCircle) → UnitAddCircle) (Pi.single j x) = g j • x := by
  show ∑ i, g i • (Pi.single j x : ι → UnitAddCircle) i = g j • x
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem dense_c : DenseRange (cmap (ι := ι)) := by
  have h1 : DenseRange (Pi.map fun _ : ι => (PG.OneBohrFive.e : ℤ → PG.OneBohrFive.bZ)) :=
    DenseRange.piMap fun _ => PG.OneBohrFive.dense_e
  have h2 : Function.Surjective (glue (ι := ι)) := fun f => ⟨coord f, glue_coord f⟩
  have h3 := h2.denseRange.comp h1 glue_cont
  have h4 : glue ∘ (Pi.map fun _ : ι => (PG.OneBohrFive.e : ℤ → PG.OneBohrFive.bZ)) = cmap :=
    funext fun g => glue_e g
  rwa [h4] at h3

/-! ### The automorphism -/

variable (p : Equiv.Perm ι)

noncomputable def amap : (ι → UnitAddCircle) →+ (ι → UnitAddCircle) where
  toFun t i := t i + (2 : ℤ) • N (t (p i))
  map_zero' := by
    funext i
    simp
  map_add' s t := by
    funext i
    simp only [Pi.add_apply, map_add, smul_add]
    abel

theorem left_inverse : ∃ b : (ι → UnitAddCircle) →+ (ι → UnitAddCircle), ∀ t, b (amap p t) = t := by
  set m := orderOf p with hm
  have mpos : 0 < m := orderOf_pos p
  set d : ℚ := 1 - (-2) ^ m with hd
  have d0 : d ≠ 0 := by
    intro h
    have h1 : ((-2 : ℚ)) ^ m = 1 := by rw [hd, sub_eq_zero] at h; exact h.symm
    have h2 : |((-2 : ℚ)) ^ m| = 1 := by rw [h1, abs_one]
    rw [abs_pow, abs_neg, abs_two] at h2
    exact absurd h2 (ne_of_gt (one_lt_pow₀ one_lt_two mpos.ne'))
  let z : (ι → ℝ) → ι → ℝ := fun y i => d⁻¹ • ∑ k ∈ Finset.range m, ((-2 : ℚ)) ^ k • nR (y ((p ^ k) i))
  let B : (ι → ℝ) →+ (ι → ℝ) := AddMonoidHom.mk' (fun y i => y i - nR (y i) + z y i) (by
    intro y y'
    funext i
    simp only [z, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
    abel)
  let A : (ι → ℝ) → (ι → ℝ) := fun x i => x i + (2 : ℚ) • nR (x (p i))
  have nA : ∀ x i, nR (A x i) = nR (x i) + (2 : ℚ) • nR (x (p i)) := by
    intro x i
    simp only [A, map_add, map_smul, nR_nR]
  have zA : ∀ x i, z (A x) i = nR (x i) := by
    intro x i
    set u : ℕ → ℝ := fun k => ((-2 : ℚ)) ^ k • nR (x ((p ^ k) i)) with hu
    have step : ∀ k, ((-2 : ℚ)) ^ k • nR (A x ((p ^ k) i)) = u k - u (k + 1) := by
      intro k
      have h1 : p ((p ^ k) i) = (p ^ (k + 1)) i := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [nA, h1]
      simp only [hu, Rat.smul_def, pow_succ]
      push_cast
      ring
    have h2 : ∑ k ∈ Finset.range m, ((-2 : ℚ)) ^ k • nR (A x ((p ^ k) i)) = u 0 - u m := by
      rw [Finset.sum_congr rfl fun k _ => step k]
      exact Finset.sum_range_sub' u m
    have h3 : u 0 - u m = d • nR (x i) := by
      have h4 : (p ^ m) i = i := by rw [hm, pow_orderOf_eq_one, Equiv.Perm.one_apply]
      simp only [hu, pow_zero, one_smul, Equiv.Perm.one_apply, h4, hd, sub_smul]
    simp only [z]
    rw [h2, h3, smul_smul, inv_mul_cancel₀ d0, one_smul]
  have BA : ∀ x, B (A x) = x := by
    intro x
    funext i
    show A x i - nR (A x i) + z (A x) i = x i
    rw [zA, nA]
    simp only [A]
    abel
  have Bint : ∀ j : ι → ℤ, B (fun i => (j i : ℝ)) = fun i => (j i : ℝ) := by
    intro j
    funext i
    show (j i : ℝ) - nR (j i : ℝ) + z (fun i => (j i : ℝ)) i = (j i : ℝ)
    simp only [z, nR_int, smul_zero, Finset.sum_const_zero, sub_zero, add_zero]
  let π : (ι → ℝ) →+ (ι → UnitAddCircle) :=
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
  let b : (ι → UnitAddCircle) →+ (ι → UnitAddCircle) := π.liftOfSurjective πs ⟨π.comp B, ker⟩
  have bπ : ∀ x, b (π x) = π (B x) := fun x => π.liftOfRightInverse_comp_apply _ _ ⟨π.comp B, ker⟩ x
  refine ⟨b, fun t => ?_⟩
  obtain ⟨x, rfl⟩ := πs t
  have h1 : amap p (π x) = π (A x) := by
    funext i
    show (x i : UnitAddCircle) + (2 : ℤ) • N (x (p i) : UnitAddCircle)
      = ((x i + (2 : ℚ) • nR (x (p i)) : ℝ) : UnitAddCircle)
    rw [N_coe, AddCircle.coe_add, ← AddCircle.coe_zsmul]
    congr 2
    rw [zsmul_eq_mul, Rat.smul_def]
    norm_num
  rw [h1, bπ, BA]

/-- The automorphism of `bZd` induced by `amap`. -/
noncomputable def alpha : bZd ι →+ bZd ι where
  toFun f := ⟨fun t => (f : (ι → UnitAddCircle) → UnitAddCircle) (amap p t), fun s t => by
    show (f : (ι → UnitAddCircle) → UnitAddCircle) (amap p (s + t)) = _
    rw [map_add]
    exact f.2 _ _⟩
  map_zero' := Subtype.ext (funext fun _ => rfl)
  map_add' _ _ := Subtype.ext (funext fun _ => rfl)

theorem alpha_cont : Continuous (alpha p) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_pi fun t => (continuous_apply (amap p t)).comp continuous_subtype_val

theorem alpha_surj : Function.Surjective (alpha p) := by
  obtain ⟨b, hb⟩ := left_inverse p
  intro f
  refine ⟨⟨fun t => (f : (ι → UnitAddCircle) → UnitAddCircle) (b t), fun s t => by
    show (f : (ι → UnitAddCircle) → UnitAddCircle) (b (s + t)) = _
    rw [map_add]
    exact f.2 _ _⟩, Subtype.ext (funext fun t => ?_)⟩
  show (f : (ι → UnitAddCircle) → UnitAddCircle) (b (amap p t)) = _
  rw [hb]

noncomputable def M : AddSubgroup (bZd ι) := ((alpha p).comp cmap).range

/-- The coordinate `j` of the difference of a point of `ℤ^ι` and a point of `M`. -/
theorem diff_single (g m : ι → ℤ) (j : ι) (x : UnitAddCircle) :
    (cmap g - alpha p (cmap m) : bZd ι).1 (Pi.single j x)
      = (g j - m j) • x + (-(2 * m (p.symm j))) • N x := by
  have h1 : (alpha p (cmap m) : bZd ι).1 (Pi.single j x) = m j • x + (2 * m (p.symm j)) • N x := by
    show ∑ i, m i • ((Pi.single j x : ι → UnitAddCircle) i
      + (2 : ℤ) • N ((Pi.single j x : ι → UnitAddCircle) (p i))) = _
    simp only [smul_add, Finset.sum_add_distrib]
    congr 1
    · exact cmap_single m j x
    · rw [Finset.sum_eq_single (p.symm j)]
      · rw [p.apply_symm_apply, Pi.single_eq_same, smul_smul, mul_comm]
      · intro i _ hi
        have h2 : p i ≠ j := fun h => hi (by rw [← h, p.symm_apply_apply])
        rw [Pi.single_eq_of_ne h2, map_zero, smul_zero, smul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
  show (cmap g).1 (Pi.single j x) - (alpha p (cmap m)).1 (Pi.single j x) = _
  rw [h1, cmap_single, sub_smul, neg_smul]
  abel

theorem dense_data : DenseRange (cmap (ι := ι)) ∧ (M p : Set (bZd ι)).Countable ∧ Dense (M p : Set (bZd ι)) ∧
    ∀ g : ι → ℤ, cmap g ∈ M p → g = 0 := by
  refine ⟨dense_c, ?_, ?_, fun g hg => ?_⟩
  · exact countable_range _
  · exact (alpha_surj p).denseRange.comp dense_c (alpha_cont p)
  · obtain ⟨m, hm⟩ := hg
    have h1 : cmap g - alpha p (cmap m) = 0 := sub_eq_zero.2 hm.symm
    have h2 : ∀ j, g j - m j = 0 ∧ -(2 * m (p.symm j)) = 0 := by
      intro j
      refine coeffs _ _ fun x => ?_
      rw [← diff_single, h1]
      rfl
    funext j
    have h3 : m j = 0 := by
      have h4 := (h2 (p j)).2
      rw [p.symm_apply_apply] at h4
      omega
    have h5 := (h2 j).1
    show g j = 0
    omega

/-! ### The adherence -/

/-- The adherence of the PG of `M`. -/
def D (A : Set (ι → ℤ)) : Set (ι → ℤ) :=
  {g | ∃ m ∈ M p, cmap g - m ∈ closure (cmap '' A)}

/-- The elements supported in `J`. -/
def H (J : Set ι) : Set (ι → ℤ) := {g | ∀ j ∉ J, g j = 0}

theorem mem_closure_H (J : Set ι) (f : bZd ι) :
    f ∈ closure (cmap '' H J) ↔ ∀ j ∉ J, ∀ x : UnitAddCircle, f.1 (Pi.single j x) = 0 := by
  classical
  constructor
  · intro h j hj x
    have h1 : closure (cmap '' H J) ⊆ {f : bZd ι | f.1 (Pi.single j x) = 0} := by
      refine closure_minimal ?_ (isClosed_eq ((continuous_apply _).comp continuous_subtype_val) continuous_const)
      rintro _ ⟨g, hg, rfl⟩
      show (cmap g).1 (Pi.single j x) = 0
      rw [cmap_single, hg j hj, zero_smul]
    exact h1 h
  · intro h
    set T : ι → Set PG.OneBohrFive.bZ := fun i => if i ∈ J then range PG.OneBohrFive.e else {0} with hT
    have h1 : coord f ∈ closure (Set.pi univ T) := by
      rw [closure_pi_set]
      intro i _
      by_cases hi : i ∈ J
      · simp only [hT, if_pos hi]
        exact PG.OneBohrFive.dense_e (coord f i)
      · simp only [hT, if_neg hi]
        refine subset_closure ?_
        rw [mem_singleton_iff]
        exact Subtype.ext (funext fun x => h i hi x)
    have h2 := image_closure_subset_closure_image glue_cont (mem_image_of_mem glue h1)
    rw [glue_coord] at h2
    refine closure_mono ?_ h2
    rintro _ ⟨v, hv, rfl⟩
    have h3 : ∀ i, ∃ k : ℤ, (i ∉ J → k = 0) ∧ PG.OneBohrFive.e k = v i := by
      intro i
      have h4 := hv i (mem_univ _)
      by_cases hi : i ∈ J
      · simp only [hT, if_pos hi] at h4
        obtain ⟨k, hk⟩ := h4
        exact ⟨k, fun h => absurd hi h, hk⟩
      · simp only [hT, if_neg hi, mem_singleton_iff] at h4
        exact ⟨0, fun _ => rfl, by rw [map_zero, h4]⟩
    choose k hk0 hk using h3
    refine ⟨k, fun j hj => hk0 j hj, ?_⟩
    rw [← glue_e]
    exact congrArg glue (funext hk)

theorem D_coord (J : Set ι) : D p (H J) = H (J ∪ p ⁻¹' J) := by
  classical
  have key : ∀ g m : ι → ℤ, cmap g - alpha p (cmap m) ∈ closure (cmap '' H J)
      ↔ ∀ j ∉ J, g j = m j ∧ m (p.symm j) = 0 := by
    intro g m
    rw [mem_closure_H]
    constructor
    · intro h j hj
      have h1 := coeffs _ _ fun x => (diff_single p g m j x).symm.trans (h j hj x)
      exact ⟨by omega, by omega⟩
    · intro h j hj x
      rw [diff_single, (h j hj).1, (h j hj).2, sub_self, zero_smul, mul_zero, neg_zero, zero_smul, add_zero]
  ext g
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, h⟩ j hj
    have h1 := (key g m).1 h
    have hjJ : j ∉ J := fun h => hj (Or.inl h)
    have hpj : p j ∉ J := fun h => hj (Or.inr h)
    have h2 := (h1 (p j) hpj).2
    rw [p.symm_apply_apply] at h2
    rw [(h1 j hjJ).1, h2]
  · intro hg
    let m : ι → ℤ := fun i => if p i ∈ J ∧ i ∉ J then g i else 0
    refine ⟨alpha p (cmap m), ⟨m, rfl⟩, (key g m).2 fun j hj => ⟨?_, ?_⟩⟩
    · by_cases h : p j ∈ J
      · simp [m, h, hj]
      · have h1 : g j = 0 := hg j fun h2 => h2.elim hj h
        simp [m, h, h1]
    · simp [m, hj]

theorem D_translate (x : ι → ℤ) (A : Set (ι → ℤ)) (g : ι → ℤ) (h : g ∈ D p A) :
    x + g ∈ D p ((fun a => x + a) '' A) := by
  obtain ⟨m, hm, h1⟩ := h
  refine ⟨m, hm, ?_⟩
  have hc : Continuous fun f : bZd ι => cmap x + f := continuous_const.add continuous_id
  have h2 := image_closure_subset_closure_image hc (mem_image_of_mem _ h1)
  have h3 : cmap (x + g) - m = cmap x + (cmap g - m) := by rw [map_add, add_sub_assoc]
  rw [h3]
  refine closure_mono ?_ h2
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  exact ⟨x + a, ⟨a, ha, rfl⟩, map_add cmap x a⟩

theorem D_mono {A B : Set (ι → ℤ)} (h : A ⊆ B) : D p A ⊆ D p B :=
  fun _ ⟨m, hm, h1⟩ => ⟨m, hm, closure_mono (image_mono h) h1⟩

theorem closed_of_open {U : Set (ι → ℤ)} (hU : IsOpenMod (Cm cmap (M p)) U) : D p Uᶜ ⊆ Uᶜ := by
  rintro g ⟨m, hm, h⟩ hgU
  have hne : (comap cmap (𝓝 (cmap g - m)) ⊓ 𝓟 Uᶜ).NeBot := by
    refine inf_principal_neBot_iff.2 fun V hV => ?_
    obtain ⟨W, hW, hWV⟩ := mem_comap.1 hV
    obtain ⟨_, hzW, y, hy, rfl⟩ := mem_closure_iff_nhds.1 h W hW
    exact ⟨y, hWV hzW, hy⟩
  haveI := hne
  set r : Ultrafilter (ι → ℤ) := Ultrafilter.of (comap cmap (𝓝 (cmap g - m)) ⊓ 𝓟 Uᶜ) with hr
  have h1 : lam cmap r = cmap g - m :=
    lam_eq cmap (tendsto_comap.mono_left (le_trans (Ultrafilter.of_le _) inf_le_left))
  have h2 : Uᶜ ∈ r := Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self _))
  have h3 : conv (Cm cmap (M p)) (r : Filter (ι → ℤ)) g := by
    refine ⟨r.neBot.map _, fun s hs => ?_⟩
    have hs' : s = r.map (fun y => y - g) := Ultrafilter.coe_le_coe.1 (by rwa [Ultrafilter.coe_map])
    have h4 : lam cmap s = -m := by
      refine lam_eq cmap ?_
      rw [hs', Ultrafilter.coe_map, tendsto_map'_iff]
      have he : ((cmap : (ι → ℤ) →+ bZd ι) ∘ fun y => y - g) = fun y => cmap y - cmap g := by
        funext y
        simp
      rw [he]
      have h5 := (tendsto_lam cmap r).sub_const (cmap g)
      rwa [h1, sub_sub_cancel_left] at h5
    rw [h4]
    exact (M p).neg_mem hm
  exact (Ultrafilter.compl_mem_iff_notMem.1 h2) (hU g hgU _ r.neBot h3)

theorem vicinity_of_notMem {A : Set (ι → ℤ)} (h : (0 : ι → ℤ) ∉ D p A) : Aᶜ ∈ sSup (Cm cmap (M p)) := by
  refine mem_sSup.2 fun F hF => Filter.mem_iff_ultrafilter.2 fun r hr => ?_
  refine Ultrafilter.compl_mem_iff_notMem.2 fun hA => h ?_
  have h1 : lam cmap r ∈ M p := hF.2 r hr
  have h2 : lam cmap r ∈ closure (cmap '' A) :=
    mem_closure_of_tendsto (tendsto_lam cmap r) (Filter.mem_of_superset hA fun y hy => ⟨y, hy, rfl⟩)
  refine ⟨-lam cmap r, (M p).neg_mem h1, ?_⟩
  rwa [map_zero, zero_sub, neg_neg]

/-! ### Three different filters -/

theorem three_filters (p : Equiv.Perm (Fin 3)) (p0 : p 0 = 1) (p1 : p 1 = 2) (p2 : p 2 = 0) :
    (∃ A ∈ sSup (Cm cmap (M p)), ∀ O ⊆ A, (0 : Fin 3 → ℤ) ∈ O → ¬ IsOpenMod (Cm cmap (M p)) O) ∧
    (∃ O : Set (Fin 3 → ℤ), IsOpenMod (Cm cmap (M p)) O ∧ (0 : Fin 3 → ℤ) ∈ O ∧
      O ∉ @nhds (Fin 3 → ℤ) (quo cmap (M p).topologicalClosure) 0) := by
  obtain ⟨_, _, hd, hG⟩ := dense_data p
  obtain ⟨x, hx⟩ : ∃ x : Fin 3 → ℤ, x = -Pi.single 1 1 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Set (Fin 3 → ℤ), A = (fun a => x + a) '' H {0} := ⟨_, rfl⟩
  have J1 : ({0} : Set (Fin 3)) ∪ p ⁻¹' {0} = {0, 2} := by
    ext j
    fin_cases j <;> simp [p0, p1, p2]
  have J2 : ({0, 2} : Set (Fin 3)) ∪ p ⁻¹' {0, 2} = univ := by
    ext j
    fin_cases j <;> simp [p0, p1, p2]
  have h0 : (0 : Fin 3 → ℤ) ∉ D p A := by
    intro h
    have h1 := D_translate p (-x) A 0 h
    have h2 : (fun a => -x + a) '' A = H {0} := by
      rw [hA, image_image]
      simp
    rw [h2, add_zero, D_coord, J1] at h1
    have h3 := h1 1 (by simp)
    rw [hx, neg_neg, Pi.single_eq_same] at h3
    exact one_ne_zero h3
  have h00 : (0 : Fin 3 → ℤ) ∈ D p (D p A) := by
    have h1 : (fun a => x + a) '' H {0, 2} ⊆ D p A := by
      rintro _ ⟨a, ha, rfl⟩
      rw [hA]
      refine D_translate p x (H {0}) a ?_
      rwa [D_coord, J1]
    have h2 : Pi.single 1 1 ∈ D p (H {0, 2}) := by
      rw [D_coord, J2]
      exact fun j hj => absurd (mem_univ j) hj
    have h3 := D_translate p x (H {0, 2}) _ h2
    rw [hx, neg_add_cancel] at h3
    rw [hx] at h1
    exact D_mono p h1 h3
  constructor
  · refine ⟨Aᶜ, vicinity_of_notMem p h0, fun O hO h0O hopen => ?_⟩
    have h1 : A ⊆ Oᶜ := fun a ha haO => hO haO ha
    have h2 : D p (D p A) ⊆ Oᶜ :=
      (D_mono p ((D_mono p h1).trans (closed_of_open p hopen))).trans (closed_of_open p hopen)
    exact h2 h00 h0O
  · have hne : (Pi.single 0 1 : Fin 3 → ℤ) ≠ 0 := by
      intro h
      have := congrFun h 0
      simp at this
    have hcl : cmap (Pi.single 0 1 : Fin 3 → ℤ) ∈ (M p).topologicalClosure := by
      rw [← SetLike.mem_coe, AddSubgroup.topologicalClosure_coe]
      exact hd _
    exact PG.NonMetricFive.first_strict_kernel cmap (M p) hG _ hne hcl

/-- The cycle `0 → 1 → 2 → 0` satisfies the hypotheses of `three_filters`. -/
theorem exists_cycle : ∃ p : Equiv.Perm (Fin 3), p 0 = 1 ∧ p 1 = 2 ∧ p 2 = 0 :=
  ⟨finRotate 3, by decide, by decide, by decide⟩

end DenseFive
end PG
