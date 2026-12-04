import LeanCheck.TwoPrimesFlagBlocks
import LeanCheck.TwoPrimesLattice
import LeanCheck.TwoPrimesDimension

/-!
# TwoPrimes: genericity and the lower bounds for the Hausdorff dimensions

For all bases and `R > 1`, with `E` the largest of the numbers
`∑ λ(blocks) - (number of blocks - 1) R` over the divisions of the bases into blocks:

* `generic_empty` — if `E > λ` of all the bases, then the numbers with arbitrarily late windows
  `(Y, R Y]` of zero digits, and farther than `P e^(-R Y)` from the common grid at the height `Y`,
  form a residual set (Theorems 6.11 (b) and 6.16 (b) of the article);
* `dim_lower_far` — that set has Hausdorff dimension at least `E / R`;
* `dim_empty_eq_changes`, `dim_empty_eq_nonzero` — the sets of the numbers with arbitrarily late
  empty windows have dimension exactly `E / R` (Theorems 6.11 (c) and 6.16 (c)).

The subspace theorem is the **hypothesis** `SubspaceThm`, and the mass transference principle the
**hypothesis** `MassTransference`.
-/

namespace TwoPrimesFlag

open Finset Real Filter MeasureTheory TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio
open scoped ENNReal NNReal Topology

/-- The mass transference principle of Beresnevich and Velani, for balls on the line and the
dimension functions `r ↦ r ^ d` with `0 < d < 1`. -/
def MassTransference : Prop :=
  ∀ (x r : ℕ → ℝ), (∀ i, 0 < r i) → Tendsto r atTop (𝓝 0) → ∀ d : ℝ, 0 < d → d < 1 →
    (∀ᵐ y : ℝ, ∃ᶠ i in atTop, |y - x i| < r i ^ d) → ∀ a b : ℝ, a < b →
      μH[d] ({y : ℝ | ∃ᶠ i in atTop, |y - x i| < r i} ∩ Set.Ioo a b) = ⊤

variable {s : ℕ}

/-- The mass transference principle for balls indexed by heights, finitely many at each height. -/
lemma dim_of_heights (hMT : MassTransference) (F : ℕ → Finset ℝ) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hρt : Tendsto ρ atTop (𝓝 0)) (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (S : Set ℝ)
    (hne : ∀ᶠ n in atTop, (F n).Nonempty)
    (hfull : ∀ᵐ y : ℝ, ∀ᶠ n in atTop, ∃ c ∈ F n, |y - c| < ρ n ^ d)
    (hsub : ∀ y : ℝ, (∃ᶠ n in atTop, ∃ c ∈ F n, |y - c| < ρ n) → y ∈ S) :
    ENNReal.ofReal d ≤ dimH (S ∩ {y | Irrational y}) := by
  classical
  set ι := Σ n : ℕ, (F n : Set ℝ) with hι
  have : ∀ n, Finite (F n : Set ℝ) := fun n => (F n).finite_toSet.to_subtype
  have : Countable ι := inferInstance
  have : Infinite ι := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hne
    have hf : ∀ k, ∃ c, c ∈ F (N + k) := fun k => hN _ (Nat.le_add_right _ _)
    choose c hc using hf
    refine Infinite.of_injective (fun k : ℕ => (⟨N + k, ⟨c k, hc k⟩⟩ : ι)) fun a b h => ?_
    have h1 : N + a = N + b := (Sigma.mk.inj_iff.1 h).1
    omega
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ι) := nonempty_equiv_of_countable
  set x : ℕ → ℝ := fun i => ((e i).2 : ℝ) with hx
  set r : ℕ → ℝ := fun i => ρ (e i).1 with hr
  have hheight : Tendsto (fun i => (e i).1) atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
    have hfin : {p : ι | ¬ N ≤ p.1}.Finite := by
      have : {p : ι | ¬ N ≤ p.1} ⊆ ⋃ n ∈ Set.Iio N, Set.range (fun c : (F n : Set ℝ) =>
          (⟨n, c⟩ : ι)) := by
        intro p hp
        exact Set.mem_biUnion (show p.1 ∈ Set.Iio N from not_le.1 hp) ⟨p.2, rfl⟩
      exact ((Set.finite_Iio N).biUnion fun n _ => Set.finite_range _).subset this
    exact hfin.preimage e.injective.injOn
  have hrpos : ∀ i, 0 < r i := fun i => hρ _
  have hrt : Tendsto r atTop (𝓝 0) := hρt.comp hheight
  have hae : ∀ᵐ y : ℝ, ∃ᶠ i in atTop, |y - x i| < r i ^ d := by
    filter_upwards [hfull] with y hy
    rw [Nat.frequently_atTop_iff_infinite]
    intro hfin
    obtain ⟨N, hN⟩ := eventually_atTop.1 hy
    obtain ⟨M, hM⟩ := (hfin.image fun i => (e i).1).bddAbove
    obtain ⟨c, hc, hyc⟩ := hN (max N (M + 1)) (le_max_left _ _)
    set i := e.symm ⟨max N (M + 1), ⟨c, hc⟩⟩ with hi
    have hei : e i = ⟨max N (M + 1), ⟨c, hc⟩⟩ := e.apply_symm_apply _
    have hxi : x i = c := congrArg (fun p : ι => ((p.2 : ℝ))) hei
    have hri : r i = ρ (max N (M + 1)) := congrArg (fun p : ι => ρ p.1) hei
    have h1 : i ∈ {i | |y - x i| < r i ^ d} := by
      show |y - x i| < r i ^ d
      rw [hxi, hri]
      exact hyc
    have h2 : (e i).1 ≤ M := hM ⟨i, h1, rfl⟩
    have h5 : (e i).1 = max N (M + 1) := congrArg Sigma.fst hei
    have := le_max_right N (M + 1)
    omega
  have htop := hMT x r hrpos hrt d hd0 hd1 hae 0 1 one_pos
  have hS : {y : ℝ | ∃ᶠ i in atTop, |y - x i| < r i} ∩ Set.Ioo 0 1 ⊆ S := by
    rintro y ⟨hy, _⟩
    refine hsub y (frequently_atTop.2 fun N => ?_)
    obtain ⟨i0, hi0⟩ := eventually_atTop.1 (hheight.eventually_ge_atTop N)
    obtain ⟨i, hi, hiy⟩ := frequently_atTop.1 hy i0
    exact ⟨(e i).1, hi0 i hi, x i, (e i).2.2, hiy⟩
  have h1 : μH[d] S = ⊤ := top_le_iff.1 (htop ▸ measure_mono hS)
  have h2 : μH[d] (S ∩ {y | Irrational y}) = ⊤ := by
    have hc : μH[d] (Set.range ((↑) : ℚ → ℝ)) = 0 := by
      have : NullSingletonClass (μH[d] : Measure ℝ) := Measure.nullSingletonClass_hausdorff ℝ hd0
      exact (Set.countable_range _).measure_zero _
    have e1 : S ∩ {y | Irrational y} = S \ Set.range ((↑) : ℚ → ℝ) := rfl
    rw [e1, measure_diff_null hc, h1]
  have h3 : ((d.toNNReal : ℝ≥0) : ℝ) = d := Real.coe_toNNReal d hd0.le
  have h4 := le_dimH_of_hausdorffMeasure_eq_top (s := S ∩ {y | Irrational y}) (d := d.toNNReal)
    (by rwa [h3])
  exact h4

/-- A rational of the grid of the first `n` places is followed by zeros. -/
lemma zero_digits {l : ℕ} (hl : 2 ≤ l) {Y R P ξ : ℝ} (hY : 0 ≤ Y) (hR : 1 < R) (hP : (l : ℝ) ≤ P)
    {γ : ℚ} (hγ : InLat (l ^ ⌊Y / log l⌋₊) γ) (h0 : (γ : ℝ) < ξ)
    (h1 : ξ - γ < exp (-(R * Y)) / P) {j : ℕ} (hj1 : Y < (j : ℝ) * log l)
    (hj2 : (j : ℝ) * log l ≤ R * Y) : digit l ξ j = 0 ∧ digit l ξ (j + 1) = 0 := by
  have hlog : 0 < log (l : ℝ) := log_pos (by exact_mod_cast (show 1 < l by omega))
  have hlR : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hP0 : 0 < P := lt_of_lt_of_le hlR hP
  set n := ⌊Y / log (l : ℝ)⌋₊ with hn
  have hnj : n < j := by
    have h2 : Y / log (l : ℝ) < j := (div_lt_iff₀ hlog).2 hj1
    exact (Nat.floor_lt (div_nonneg hY hlog.le)).2 h2
  obtain ⟨z, hz⟩ := hγ
  have hzR : (γ : ℝ) * (l : ℝ) ^ n = (z : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hz
    simpa using this
  have hfl : ∀ k, n ≤ k → ((k : ℝ) - 1) * log l ≤ R * Y →
      ⌊ξ * (l : ℝ) ^ k⌋ = z * (l : ℤ) ^ (k - n) := by
    intro k hnk hk
    rw [Int.floor_eq_iff]
    have hγk : (γ : ℝ) * (l : ℝ) ^ k = ((z * (l : ℤ) ^ (k - n) : ℤ) : ℝ) := by
      have e : (l : ℝ) ^ k = (l : ℝ) ^ n * (l : ℝ) ^ (k - n) := by
        rw [← pow_add]; congr 1; omega
      push_cast
      rw [e, ← hzR]; ring
    have hlk : (0 : ℝ) < (l : ℝ) ^ k := pow_pos hlR _
    have hsmall : (ξ - γ) * (l : ℝ) ^ k < 1 := by
      have h2 : (l : ℝ) ^ k ≤ l * exp (R * Y) := by
        have e : (l : ℝ) ^ k = exp ((k : ℝ) * log l) := by
          rw [exp_nat_mul, exp_log hlR]
        have e2 : (l : ℝ) * exp (R * Y) = exp (log l + R * Y) := by
          rw [exp_add, exp_log hlR]
        rw [e, e2, exp_le_exp]
        have e3 : (k : ℝ) * log l = ((k : ℝ) - 1) * log l + log l := by ring
        linarith
      have h3 : (ξ - γ) * (l : ℝ) ^ k < exp (-(R * Y)) / P * (l * exp (R * Y)) := by
        exact mul_lt_mul h1 h2 hlk (div_nonneg (exp_pos _).le hP0.le)
      have h4 : exp (-(R * Y)) / P * (l * exp (R * Y)) = (l : ℝ) / P := by
        rw [exp_neg]
        have := (exp_pos (R * Y)).ne'
        field_simp
      rw [h4] at h3
      exact lt_of_lt_of_le h3 ((div_le_one hP0).2 hP)
    have h5 : 0 ≤ (ξ - γ) * (l : ℝ) ^ k := mul_nonneg (by linarith) hlk.le
    have e : ξ * (l : ℝ) ^ k = (γ : ℝ) * (l : ℝ) ^ k + (ξ - γ) * (l : ℝ) ^ k := by ring
    rw [e, hγk]
    exact ⟨by linarith, by linarith⟩
  have hzero : ∀ k, n < k → ((k : ℝ) - 1) * log l ≤ R * Y → digit l ξ k = 0 := by
    intro k hk hk2
    have h2 : ((((k - 1 : ℕ)) : ℝ) - 1) * log l ≤ R * Y := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hlog.le) hk2
      have : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
      linarith
    unfold digit
    rw [hfl k hk.le hk2, hfl (k - 1) (by omega) h2]
    have e : (l : ℤ) ^ (k - n) = (l : ℤ) * (l : ℤ) ^ (k - 1 - n) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]; ring
  refine ⟨hzero j hnj (le_trans (mul_le_mul_of_nonneg_right (by linarith) hlog.le) hj2),
    hzero (j + 1) (Nat.lt_succ_of_lt hnj) ?_⟩
  push_cast
  rwa [add_sub_cancel_right]

/-- The set of the numbers with arbitrarily late windows of zeros, far from the common grid. -/
def farSet (l : Fin s → ℕ) (R : ℝ) : Set ℝ :=
  {ξ | ∀ Y0 : ℝ, ∃ Y : ℝ, Y0 ≤ Y ∧
    (∀ (i : Fin s) (j : ℕ), Y < (j : ℝ) * log (l i) → (j : ℝ) * log (l i) ≤ R * Y →
      digit (l i) ξ j = 0 ∧ digit (l i) ξ (j + 1) = 0) ∧
    ∀ q : ℤ, (∑ i, (l i : ℝ)) * exp (-(R * Y)) < |ξ - (q : ℝ) / ((Lc l * gAll l Y : ℕ) : ℝ)|}

set_option maxHeartbeats 1000000 in
/-- **The covering.**  With a partition into `m ≥ 2` blocks which attains the largest value `E`,
and is the smallest such, every real number is close to an admissible choice of grid points. -/
theorem block_cover (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (R : ℝ) (hR : 1 < R) {m : ℕ} (hm : 2 ≤ m) (a : Fin s → Fin m)
    (ha : Function.Surjective a) (E μ η : ℝ)
    (hEdef : (∑ u, lamB l a u) - ((m : ℝ) - 1) * R = E)
    (hmax : ∀ k, 2 ≤ k → ∀ f : Fin s → Fin k, Function.Surjective f →
      (∑ t, lamB l f t) - ((k : ℝ) - 1) * R ≤ E)
    (hless : ∀ k, 2 ≤ k → k < m → ∀ f : Fin s → Fin k, Function.Surjective f →
      (∑ t, lamB l f t) - ((k : ℝ) - 1) * R ≤ E - μ)
    (hη : 0 < η) (hημ : η < μ) (hEη : lamAll l < E - η) (hE1 : E ≤ 1) (u0 : Fin m) :
    ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ x : ℝ, ∃ γ : Fin m → ℚ,
      (∀ i, InLat (l i ^ ⌊Y / log (l i)⌋₊) (γ (a i))) ∧
      |x - γ u0| ≤ exp (-((E - η) * Y)) / 4 ∧
      ∀ u, 0 ≤ (γ u0 : ℝ) - γ u ∧
        (γ u0 : ℝ) - γ u ≤ exp (-(R * Y)) / (2 * ∑ i, (l i : ℝ)) := by
  classical
  have hs0 : 0 < s := by omega
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs0⟩, mem_univ _⟩
  set P : ℝ := ∑ i, (l i : ℝ) with hP
  have hP2 : 2 ≤ P := by
    have h1 : (l ⟨0, hs0⟩ : ℝ) ≤ P :=
      single_le_sum (f := fun i => (l i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ _)
    have h2 : (2 : ℝ) ≤ l ⟨0, hs0⟩ := by exact_mod_cast hl _
    linarith
  have hP0 : 0 < P := by linarith
  have hlc0 : 0 ≤ lamAll l := by
    rw [lamAll, dif_pos hne]; exact lam_nonneg l univ hne
  have hEη0 : 0 < E - η := lt_of_le_of_lt hlc0 hEη
  have hEηR : E - η < R := by linarith
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm1n : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hBne : ∀ u : Fin m, (univ.filter fun i => a i = u).Nonempty := by
    intro u
    obtain ⟨i, hi⟩ := ha u
    exact ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  set g : ℝ → Fin m → ℕ := fun Y u => gcdA l (univ.filter fun i => a i = u) Y with hg
  have hg0 : ∀ Y u, 0 < g Y u := fun Y u => gcdA_pos hl _ (hBne u) Y
  have hgR : ∀ Y u, (0 : ℝ) < g Y u := fun Y u => by exact_mod_cast hg0 Y u
  have hgdvd : ∀ Y i, g Y (a i) ∣ l i ^ ⌊Y / log (l i)⌋₊ := fun Y i =>
    gcdA_dvd l _ Y (mem_filter.2 ⟨mem_univ i, rfl⟩)
  have hClog : ∀ u : Fin m, ∃ C : ℝ, ∀ Y : ℝ, 0 ≤ Y → lamB l a u * Y - C ≤ log (g Y u) := by
    intro u
    obtain ⟨C, hC⟩ := log_gcdA hl _ (hBne u)
    refine ⟨C, fun Y hY => ?_⟩
    have e : lamB l a u = lam l _ (hBne u) := by rw [lamB, dif_pos (hBne u)]
    rw [e]
    exact (hC Y hY).1
  choose Cg hCg using hClog
  set w : ℝ → ℝ := fun Y => exp (-((E - η) * Y)) with hw
  set δ : ℝ → ℝ := fun Y => exp (-(R * Y)) / (2 * P) with hδ
  have hw0 : ∀ Y, 0 < w Y := fun Y => exp_pos _
  have hδ0 : ∀ Y, 0 < δ Y := fun Y => div_pos (exp_pos _) (by linarith)
  have hδw : ∀ Y, 0 ≤ Y → δ Y ≤ w Y := by
    intro Y hY
    have h1 : δ Y ≤ exp (-(R * Y)) := div_le_self (exp_pos _).le (by linarith)
    exact h1.trans (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hEηR.le hY)))
  -- the lattice
  set A : ℝ → Matrix (Fin m) (Fin m) ℝ := fun Y => Matrix.of fun u v =>
    if u = u0 then (if v = u0 then 4 / (w Y * g Y u0) else 0)
    else (if v = u0 then 2 / (δ Y * g Y u0) else if v = u then -(2 / (δ Y * g Y u)) else 0)
    with hA
  set T : ℝ → (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := fun Y => Matrix.toLin' (A Y) with hT
  have hTa0 : ∀ Y (y : Fin m → ℝ), T Y y u0 = 4 / w Y * (y u0 / g Y u0) := by
    intro Y y
    show (A Y).mulVec y u0 = _
    simp only [Matrix.mulVec, dotProduct, hA, Matrix.of_apply, if_true]
    rw [sum_eq_single u0]
    · rw [if_pos rfl]; ring
    · intro v _ hv; rw [if_neg hv, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  have hTa : ∀ Y (y : Fin m → ℝ) u, u ≠ u0 →
      T Y y u = 2 / δ Y * (y u0 / g Y u0 - y u / g Y u) := by
    intro Y y u hu
    show (A Y).mulVec y u = _
    simp only [Matrix.mulVec, dotProduct, hA, Matrix.of_apply, if_neg hu]
    have e : ∀ v, (if v = u0 then 2 / (δ Y * g Y u0) else if v = u then -(2 / (δ Y * g Y u))
        else 0) * y v = (if v = u0 then 2 / (δ Y * g Y u0) * y u0 else 0)
          + (if v = u then -(2 / (δ Y * g Y u)) * y u else 0) := by
      intro v
      by_cases h1 : v = u0
      · subst h1
        rw [if_pos rfl, if_pos rfl, if_neg (Ne.symm hu), add_zero]
      · by_cases h2 : v = u
        · subst h2
          rw [if_neg h1, if_neg h1, if_pos rfl, if_pos rfl, zero_add]
        · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, zero_mul, add_zero]
    rw [sum_congr rfl fun v _ => e v, sum_add_distrib, sum_ite_eq' univ u0, sum_ite_eq' univ u,
      if_pos (mem_univ _), if_pos (mem_univ _)]
    ring
  -- the determinant
  have hu0min : ∀ u : Fin m, u0 ≤ u ∨ u < u0 := fun u => le_or_gt u0 u
  set σ : Fin m ≃ Fin m := Equiv.swap u0 ⟨0, by omega⟩ with hσ
  have hdetA : ∀ Y, |(A Y).det| = (4 / w Y) * (2 / δ Y) ^ (m - 1) / ∏ u, (g Y u : ℝ) := by
    intro Y
    set B : Matrix (Fin m) (Fin m) ℝ := (A Y).submatrix σ σ with hB
    have hBdet : B.det = (A Y).det := Matrix.det_submatrix_equiv_self σ (A Y)
    have hσ0 : σ ⟨0, by omega⟩ = u0 := by rw [hσ, Equiv.swap_apply_right]
    have htri : B.BlockTriangular OrderDual.toDual := by
      intro p q hpq
      have hpq' : p < q := OrderDual.toDual_lt_toDual.1 hpq
      have hq0 : σ q ≠ u0 := by
        intro h
        have h1 : q = ⟨0, by omega⟩ := σ.injective (h.trans hσ0.symm)
        have h2 : p.val < q.val := hpq'
        rw [h1] at h2
        exact Nat.not_lt_zero _ h2
      have hqp : σ q ≠ σ p := fun h => absurd (σ.injective h) (ne_of_gt hpq')
      show A Y (σ p) (σ q) = 0
      simp only [hA, Matrix.of_apply]
      by_cases hp : σ p = u0
      · rw [if_pos hp, if_neg hq0]
      · rw [if_neg hp, if_neg hq0, if_neg hqp]
    have hdiag : ∀ p, |B p p| = (if σ p = u0 then 4 / w Y else 2 / δ Y) / g Y (σ p) := by
      intro p
      show |A Y (σ p) (σ p)| = _
      simp only [hA, Matrix.of_apply]
      by_cases hp : σ p = u0
      · rw [if_pos hp, if_pos hp, if_pos hp, hp, abs_of_pos (div_pos four_pos
          (mul_pos (hw0 Y) (hgR Y u0))), div_div]
      · rw [if_neg hp, if_neg hp, if_neg hp, if_true, abs_neg, abs_of_pos (div_pos two_pos
          (mul_pos (hδ0 Y) (hgR Y (σ p)))), div_div]
    rw [← hBdet, Matrix.det_of_isLowerTriangular B htri, abs_prod,
      prod_congr rfl fun p _ => hdiag p,
      Equiv.prod_comp σ (fun u => (if u = u0 then 4 / w Y else 2 / δ Y) / g Y u), prod_div_distrib]
    congr 1
    rw [← mul_prod_erase univ _ (mem_univ u0), if_pos rfl]
    congr 1
    have h1 : ∀ u ∈ univ.erase u0, (if u = u0 then 4 / w Y else 2 / δ Y) = 2 / δ Y :=
      fun u hu => if_neg (mem_erase.1 hu).1
    rw [prod_congr rfl h1, prod_const, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
  have hdetT : ∀ Y, |LinearMap.det (T Y)| = |(A Y).det| := fun Y => by
    rw [hT]; exact congrArg abs (LinearMap.det_toLin' (A Y))
  set K : ℝ := 4 * (4 * P) ^ (m - 1) * exp (∑ u, Cg u) with hK
  have hK0 : 0 < K := mul_pos (mul_pos four_pos (pow_pos (by linarith) _)) (exp_pos _)
  have hdetpos : ∀ Y, 0 < |LinearMap.det (T Y)| := by
    intro Y
    rw [hdetT, hdetA]
    exact div_pos (mul_pos (div_pos four_pos (hw0 Y)) (pow_pos (div_pos two_pos (hδ0 Y)) _))
      (prod_pos fun u _ => hgR Y u)
  have hdetle : ∀ Y, 0 ≤ Y → |LinearMap.det (T Y)| ≤ K * exp (-(η * Y)) := by
    intro Y hY
    rw [hdetT, hdetA, div_le_iff₀ (prod_pos fun u _ => hgR Y u)]
    have hprod : exp ((∑ u, lamB l a u) * Y - ∑ u, Cg u) ≤ ∏ u, (g Y u : ℝ) := by
      have e : (∑ u, lamB l a u) * Y - ∑ u, Cg u = ∑ u, (lamB l a u * Y - Cg u) := by
        rw [sum_sub_distrib, sum_mul]
      rw [e, exp_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun u _ => ?_
      rw [← exp_log (hgR Y u), exp_le_exp]
      exact hCg u Y hY
    have e1 : 4 / w Y = 4 * exp ((E - η) * Y) := by
      simp only [hw]; rw [exp_neg, div_inv_eq_mul]
    have e2 : 2 / δ Y = 4 * P * exp (R * Y) := by
      simp only [hδ]
      rw [exp_neg]
      have := (exp_pos (R * Y)).ne'
      field_simp
      ring
    have e3 : (4 / w Y) * (2 / δ Y) ^ (m - 1)
        = K * exp (-(η * Y)) * exp ((∑ u, lamB l a u) * Y - ∑ u, Cg u) := by
      rw [e1, e2, mul_pow (4 * P), ← exp_nat_mul, hm1n, hK]
      have e4 : exp (∑ u, Cg u) * exp (-(η * Y)) * exp ((∑ u, lamB l a u) * Y - ∑ u, Cg u)
          = exp ((E - η) * Y) * exp (((m : ℝ) - 1) * (R * Y)) := by
        rw [← exp_add, ← exp_add, ← exp_add]
        congr 1
        rw [← hEdef]; ring
      linear_combination (-(4 * (4 * P) ^ (m - 1))) * e4
    rw [e3]
    exact mul_le_mul_of_nonneg_left hprod (mul_nonneg hK0.le (exp_pos _).le)
  obtain ⟨C, hC0, hcov⟩ := covering m (by omega)
  set lam : ℝ → ℝ := fun Y => (C * |LinearMap.det (T Y)|) ^ ((1 : ℝ) / ((m : ℝ) - 1)) with hlam
  have hlam0 : ∀ Y, 0 < lam Y := fun Y => rpow_pos_of_pos (mul_pos hC0 (hdetpos Y)) _
  have hlampow : ∀ Y, lam Y ^ (m - 1) = C * |LinearMap.det (T Y)| := by
    intro Y
    rw [← rpow_natCast (lam Y), hm1n]
    simp only [hlam]
    rw [← rpow_mul (mul_pos hC0 (hdetpos Y)).le, one_div_mul_cancel hm1.ne', rpow_one]
  set K2 : ℝ := (C * K) ^ ((1 : ℝ) / ((m : ℝ) - 1)) with hK2
  have hK20 : 0 < K2 := rpow_pos_of_pos (mul_pos hC0 hK0) _
  set κ1 : ℝ := η / ((m : ℝ) - 1) with hκ1
  have hκ10 : 0 < κ1 := div_pos hη hm1
  have hlamle : ∀ Y, 0 ≤ Y → lam Y ≤ K2 * exp (-(κ1 * Y)) := by
    intro Y hY
    have h1 : C * |LinearMap.det (T Y)| ≤ (C * K) * exp (-(η * Y)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hdetle Y hY) hC0.le
    have h2 := rpow_le_rpow (mul_pos hC0 (hdetpos Y)).le h1
      (show 0 ≤ (1 : ℝ) / ((m : ℝ) - 1) from (div_pos one_pos hm1).le)
    rw [mul_rpow (mul_pos hC0 hK0).le (exp_pos _).le, ← exp_mul] at h2
    have e : -(η * Y) * (1 / ((m : ℝ) - 1)) = -(κ1 * Y) := by rw [hκ1]; ring
    rwa [e] at h2
  -- no short vector
  have hshort : ∃ Y1 : ℝ, ∀ Y : ℝ, Y1 ≤ Y → ∀ z : Fin m → ℤ, z ≠ 0 →
      lam Y ≤ ‖T Y (fun u => (z u : ℝ))‖ := by
    by_contra hcon
    push Not at hcon
    choose Y hY z hz0 hzs using fun n : ℕ => hcon (n : ℝ)
    have hYt : Tendsto Y atTop atTop := tendsto_atTop_mono hY tendsto_natCast_atTop_atTop
    have hY0 : ∀ n, 0 ≤ Y n := fun n => le_trans (Nat.cast_nonneg n) (hY n)
    set γ : ℕ → Fin m → ℚ := fun n u => (z n u : ℚ) / (g (Y n) u : ℚ) with hγ
    have hγR : ∀ n u, (γ n u : ℝ) = (z n u : ℝ) / g (Y n) u := by
      intro n u; simp only [hγ]; push_cast; ring
    have hglat : ∀ n u, InLat (g (Y n) u) (γ n u) := by
      intro n u
      refine ⟨z n u, ?_⟩
      have : (g (Y n) u : ℚ) ≠ 0 := by exact_mod_cast (hg0 _ _).ne'
      simp only [hγ]
      rw [div_mul_cancel₀ _ this]
    have hlat : ∀ n i, InLat (1 * l i ^ ⌊Y n / log (l i)⌋₊) (γ n (a i)) := by
      intro n i
      rw [one_mul]
      exact (hglat n (a i)).mono (hgdvd _ i)
    have hcomp : ∀ n u, |T (Y n) (fun v => (z n v : ℝ)) u| < lam (Y n) := fun n u =>
      lt_of_le_of_lt (by
        have h := norm_le_pi_norm (T (Y n) (fun v => (z n v : ℝ))) u
        rwa [Real.norm_eq_abs] at h) (hzs n)
    have h0b : ∀ n, |(γ n u0 : ℝ)| ≤ lam (Y n) * w (Y n) / 4 := by
      intro n
      have h1 := hcomp n u0
      rw [hTa0, ← hγR, abs_mul, abs_of_pos (div_pos four_pos (hw0 _))] at h1
      have h2 := mul_le_mul_of_nonneg_left h1.le (div_nonneg (hw0 (Y n)).le four_pos.le)
      have e : w (Y n) / 4 * (4 / w (Y n) * |(γ n u0 : ℝ)|) = |(γ n u0 : ℝ)| := by
        have := (hw0 (Y n)).ne'
        field_simp
      rw [e] at h2
      linarith
    have hdb : ∀ n u, |(γ n u0 : ℝ) - γ n u| ≤ lam (Y n) * δ (Y n) / 2 := by
      intro n u
      by_cases hu : u = u0
      · rw [hu, sub_self, abs_zero]
        exact div_nonneg (mul_nonneg (hlam0 _).le (hδ0 _).le) two_pos.le
      have h1 := hcomp n u
      rw [hTa _ _ u hu, ← hγR, ← hγR, abs_mul, abs_of_pos (div_pos two_pos (hδ0 _))] at h1
      have h2 := mul_le_mul_of_nonneg_left h1.le (div_nonneg (hδ0 (Y n)).le two_pos.le)
      have e : δ (Y n) / 2 * (2 / δ (Y n) * |(γ n u0 : ℝ) - γ n u|)
          = |(γ n u0 : ℝ) - γ n u| := by
        have := (hδ0 (Y n)).ne'
        field_simp
      rw [e] at h2
      linarith
    set Γ : ℕ → ℝ := fun n => lam (Y n) * w (Y n) with hΓ
    set Mm : ℕ → ℝ := fun n => lam (Y n) * δ (Y n) with hMm
    have hΓb : ∀ n u, |(γ n u : ℝ)| ≤ Γ n := by
      intro n u
      have h1 := h0b n
      have h2 := hdb n u
      have h3 := abs_sub_abs_le_abs_sub (γ n u : ℝ) (γ n u0)
      rw [abs_sub_comm] at h3
      have h4 : lam (Y n) * δ (Y n) ≤ lam (Y n) * w (Y n) :=
        mul_le_mul_of_nonneg_left (hδw _ (hY0 n)) (hlam0 _).le
      have h5 : |(γ n u : ℝ)| - |(γ n u0 : ℝ)| ≤ |(γ n u0 : ℝ) - γ n u| := by
        have h6 := abs_sub_abs_le_abs_sub (γ n u : ℝ) (γ n u0)
        rwa [abs_sub_comm (γ n u : ℝ)] at h6
      have h7 : 0 ≤ lam (Y n) * w (Y n) := mul_nonneg (hlam0 _).le (hw0 _).le
      simp only [hΓ]
      linarith
    have hMmb : ∀ n u v, |(γ n u : ℝ) - γ n v| ≤ Mm n := by
      intro n u v
      have h1 := hdb n u
      have h2 := hdb n v
      have h3 := abs_sub_le (γ n u : ℝ) (γ n u0) (γ n v)
      rw [abs_sub_comm (γ n u : ℝ) (γ n u0)] at h3
      simp only [hMm]
      linarith
    have hlam1 : ∀ᶠ n in atTop, lam (Y n) ≤ 1 := by
      have h1 : Tendsto (fun n => K2 * exp (-(κ1 * Y n))) atTop (𝓝 (K2 * 0)) :=
        (tendsto_exp_neg_atTop_nhds_zero.comp (hYt.const_mul_atTop hκ10)).const_mul _
      rw [mul_zero] at h1
      filter_upwards [h1.eventually_le_const one_pos] with n hn
      exact le_trans (hlamle _ (hY0 n)) hn
    have hallne : ∀ᶠ n in atTop, ∃ u v, γ n u ≠ γ n v := by
      filter_upwards [hlam1, hYt.eventually_gt_atTop 0] with n hn hn0
      by_contra hall
      push Not at hall
      have hcommon : InLat (1 * gAll l (Y n)) (γ n u0) :=
        common_inLat hs0 1 (Y n) fun i => by rw [hall u0 (a i)]; exact hlat n i
      rw [one_mul] at hcommon
      obtain ⟨q, hq⟩ := hcommon
      have hG0 : 0 < gAll l (Y n) := gcdA_pos hl univ hne (Y n)
      have hγ0 : γ n u0 = 0 := by
        by_contra h
        have hq0 : q ≠ 0 := by
          intro h2
          rw [h2, Int.cast_zero, mul_eq_zero] at hq
          rcases hq with h3 | h3
          · exact h h3
          · exact hG0.ne' (by exact_mod_cast h3)
        have h3 : (1 : ℝ) ≤ |(γ n u0 : ℝ)| * gAll l (Y n) := by
          have h4 : (γ n u0 : ℝ) * (gAll l (Y n) : ℝ) = (q : ℝ) := by
            have := congrArg (fun t : ℚ => (t : ℝ)) hq
            simpa using this
          have h5 : |(γ n u0 : ℝ) * (gAll l (Y n) : ℝ)| = |(q : ℝ)| := by rw [h4]
          rw [abs_mul, Nat.abs_cast] at h5
          rw [h5]
          exact_mod_cast Int.one_le_abs hq0
        have h6 : |(γ n u0 : ℝ)| ≤ w (Y n) / 4 := by
          refine (h0b n).trans (div_le_div_of_nonneg_right ?_ four_pos.le)
          exact mul_le_of_le_one_left (hw0 _).le hn
        have h7 : |(γ n u0 : ℝ)| * gAll l (Y n) ≤ w (Y n) / 4 * exp (lamAll l * Y n) :=
          mul_le_mul h6 (gAll_le hl hs0 (hY0 n)) (Nat.cast_nonneg _)
            (div_nonneg (hw0 _).le four_pos.le)
        have h8 : w (Y n) * exp (lamAll l * Y n) ≤ 1 := by
          simp only [hw]
          rw [← exp_add, exp_le_one_iff]
          have := mul_le_mul_of_nonneg_right hEη.le hn0.le
          linarith
        have e : w (Y n) / 4 * exp (lamAll l * Y n) = w (Y n) * exp (lamAll l * Y n) / 4 := by
          ring
        linarith
      apply hz0 n
      funext u
      have h1 : γ n u = 0 := by rw [hall u u0, hγ0]
      have h2 : (g (Y n) u : ℚ) ≠ 0 := by exact_mod_cast (hg0 _ _).ne'
      simp only [hγ, div_eq_zero_iff, h2, or_false] at h1
      exact_mod_cast h1
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hallne.and hlam1)
    set Y' : ℕ → ℝ := fun n => Y (n + N) with hY'
    have hY't : Tendsto Y' atTop atTop := hYt.comp (tendsto_add_atTop_nat N)
    have hΓC : ∀ n, Γ (n + N) ≤ 1 := by
      intro n
      have h1 := (hN (n + N) (Nat.le_add_left _ _)).2
      have h2 : w (Y (n + N)) ≤ 1 := by
        simp only [hw]
        exact exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hEη0.le (hY0 _)))
      exact mul_le_one₀ h1 (hw0 _).le h2
    have hrel : ∀ c : Fin m → ℚ, (∃ᶠ n in atTop, ∑ u, c u * γ (n + N) u = 0) → ∑ u, c u = 0 := by
      intro c hc
      by_contra hsum
      set τ : ℝ := |((∑ u, c u : ℚ) : ℝ)| with hτ
      have hτ0 : 0 < τ := abs_pos.2 (by exact_mod_cast hsum)
      set Ac : ℝ := ∑ u, |(c u : ℝ)| with hAc
      have hAc0 : 0 ≤ Ac := sum_nonneg fun _ _ => abs_nonneg _
      set Bc : ℝ := Ac / τ + 1 with hBc
      have hBc0 : 0 < Bc := by
        have := div_nonneg hAc0 hτ0.le
        rw [hBc]; linarith
      have htend : Tendsto (fun n => exp (-((R - 1) * Y' n))) atTop (𝓝 0) :=
        tendsto_exp_neg_atTop_nhds_zero.comp (hY't.const_mul_atTop (by linarith))
      have hsmall : ∀ᶠ n in atTop, exp (-((R - 1) * Y' n)) < 1 / Bc :=
        htend.eventually_lt_const (one_div_pos.2 hBc0)
      obtain ⟨n, hn, hnsmall⟩ := (hc.and_eventually hsmall).exists
      set k := n + N with hk
      have hlk := (hN k (Nat.le_add_left _ _)).2
      have hall : ∀ u, |(γ k u : ℝ)| ≤ Bc * exp (-(R * Y k)) := by
        intro u
        have h1 : (γ k u0 : ℝ) * ((∑ v, c v : ℚ) : ℝ)
            = ∑ v, (c v : ℝ) * ((γ k u0 : ℝ) - γ k v) := by
          have h2 : ∑ v, (c v : ℝ) * (γ k v : ℝ) = 0 := by exact_mod_cast hn
          rw [Rat.cast_sum, mul_sum]
          simp only [mul_sub, sum_sub_distrib, h2, sub_zero]
          exact sum_congr rfl fun v _ => by ring
        have h3 : |(γ k u0 : ℝ)| * τ ≤ Ac * Mm k := by
          rw [hτ, ← abs_mul, h1, hAc, sum_mul]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hMmb k u0 v) (abs_nonneg _)
        have h4 : |(γ k u0 : ℝ)| ≤ Ac * Mm k / τ := (le_div_iff₀ hτ0).2 h3
        have h5 : |(γ k u : ℝ)| ≤ |(γ k u0 : ℝ)| + Mm k := by
          have h6 := hMmb k u u0
          have h7 := abs_sub_abs_le_abs_sub (γ k u : ℝ) (γ k u0)
          linarith
        have h8 : Mm k ≤ exp (-(R * Y k)) := by
          have h9 : δ (Y k) ≤ exp (-(R * Y k)) := div_le_self (exp_pos _).le (by linarith)
          exact le_trans (mul_le_of_le_one_left (hδ0 _).le hlk) h9
        have e : Ac * Mm k / τ + Mm k = Bc * Mm k := by rw [hBc]; ring
        have h10 := mul_le_mul_of_nonneg_left h8 hBc0.le
        linarith
      have hzero : ∀ u, γ k u = 0 := by
        intro u
        by_contra h0
        obtain ⟨i, rfl⟩ := ha u
        have h1 := lattice_low (hl i) one_ne_zero (hY0 k) (hlat k i) h0
        rw [Nat.cast_one, div_one] at h1
        have h2 := h1.trans (hall (a i))
        have h3 : exp (-(R * Y k)) = exp (-Y k) * exp (-((R - 1) * Y k)) := by
          rw [← exp_add]; congr 1; ring
        rw [h3] at h2
        have h4 : exp (-Y k) * 1 ≤ exp (-Y k) * (Bc * exp (-((R - 1) * Y k))) := by
          rw [mul_one]; refine h2.trans (le_of_eq ?_); ring
        have h5 := le_of_mul_le_mul_left h4 (exp_pos _)
        have h6 : Bc * exp (-((R - 1) * Y k)) < 1 := by
          have h7 := (lt_div_iff₀ hBc0).1 hnsmall
          rw [mul_comm] at h7
          exact h7
        linarith
      obtain ⟨u, v, huv⟩ := (hN k (Nat.le_add_left _ _)).1
      exact huv (by rw [hzero u, hzero v])
    obtain ⟨M, hMi, k, hk2, hkm, f, hf, _, hbound⟩ := flag_blocks l hl hs0 hST a ha 1 one_ne_zero Y'
      hY't (fun n => γ (n + N)) (fun n i => hlat (n + N) i) (fun n => Γ (n + N))
      (fun n => Mm (n + N)) 1 (fun n => hΓb (n + N)) (fun n => hMmb (n + N)) hΓC
      (fun n => (hN (n + N) (Nat.le_add_left _ _)).1) hrel
    set κ : ℝ := min κ1 (μ - η) with hκ
    have hκ0 : 0 < κ := lt_min hκ10 (by linarith)
    have hfin : ∀ᶠ n in atTop, K2 ^ k * exp (-(κ / 2 * Y' n)) < 1 := by
      have h2 : Tendsto (fun n => K2 ^ k * exp (-(κ / 2 * Y' n))) atTop (𝓝 (K2 ^ k * 0)) :=
        (tendsto_exp_neg_atTop_nhds_zero.comp (hY't.const_mul_atTop (half_pos hκ0))).const_mul _
      rw [mul_zero] at h2
      exact h2.eventually_lt_const one_pos
    have hfreq : ∃ᶠ n in atTop, n ∈ M := Nat.frequently_atTop_iff_infinite.2 hMi
    obtain ⟨n, hnM, h1, h2⟩ :=
      (hfreq.and_eventually ((hbound (κ / 2) (half_pos hκ0)).and hfin)).exists
    have h3 := h1 hnM
    set q := n + N with hq
    have hYq : Y' n = Y q := rfl
    rw [hYq] at h2 h3
    have hk1n : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hlamk : lam (Y q) ^ k ≤ K2 ^ k * exp (-((k : ℝ) * κ1 * Y q)) := by
      have h4 := pow_le_pow_left₀ (hlam0 _).le (hlamle _ (hY0 q)) k
      rw [mul_pow, ← exp_nat_mul] at h4
      have e : (k : ℝ) * -(κ1 * Y q) = -((k : ℝ) * κ1 * Y q) := by ring
      rwa [e] at h4
    have hδk : δ (Y q) ^ (k - 1) ≤ exp (-(((k : ℝ) - 1) * R * Y q)) := by
      have h4 : δ (Y q) ≤ exp (-(R * Y q)) := div_le_self (exp_pos _).le (by linarith)
      have h5 := pow_le_pow_left₀ (hδ0 _).le h4 (k - 1)
      rw [← exp_nat_mul, hk1n] at h5
      have e : ((k : ℝ) - 1) * -(R * Y q) = -(((k : ℝ) - 1) * R * Y q) := by ring
      rwa [e] at h5
    have h6 : Γ q * Mm q ^ (k - 1) * exp ((∑ t, lamB l f t) * Y q)
        ≤ K2 ^ k * exp (-(κ * Y q)) := by
      have e : Γ q * Mm q ^ (k - 1) = lam (Y q) ^ k * (w (Y q) * δ (Y q) ^ (k - 1)) := by
        simp only [hΓ, hMm]
        have e2 : lam (Y q) ^ k = lam (Y q) * lam (Y q) ^ (k - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [mul_pow, e2]; ring
      rw [e]
      have h7 : lam (Y q) ^ k * (w (Y q) * δ (Y q) ^ (k - 1))
          ≤ (K2 ^ k * exp (-((k : ℝ) * κ1 * Y q)))
            * (w (Y q) * exp (-(((k : ℝ) - 1) * R * Y q))) :=
        mul_le_mul hlamk (mul_le_mul_of_nonneg_left hδk (hw0 _).le)
          (mul_nonneg (hw0 _).le (pow_nonneg (hδ0 _).le _))
          (mul_nonneg (pow_nonneg hK20.le _) (exp_pos _).le)
      refine le_trans (mul_le_mul_of_nonneg_right h7 (exp_pos _).le) ?_
      have e3 : (K2 ^ k * exp (-((k : ℝ) * κ1 * Y q)))
            * (w (Y q) * exp (-(((k : ℝ) - 1) * R * Y q))) * exp ((∑ t, lamB l f t) * Y q)
          = K2 ^ k * exp ((((∑ t, lamB l f t) - ((k : ℝ) - 1) * R) - (E - η) - (k : ℝ) * κ1)
              * Y q) := by
        have e4 : exp ((((∑ t, lamB l f t) - ((k : ℝ) - 1) * R) - (E - η) - (k : ℝ) * κ1) * Y q)
            = exp (-((k : ℝ) * κ1 * Y q)) * exp (-((E - η) * Y q))
              * exp (-(((k : ℝ) - 1) * R * Y q)) * exp ((∑ t, lamB l f t) * Y q) := by
          rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
        rw [e4]; simp only [hw]; ring
      rw [e3]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (pow_nonneg hK20.le _)
      have h8 : (((∑ t, lamB l f t) - ((k : ℝ) - 1) * R) - (E - η) - (k : ℝ) * κ1) ≤ -κ := by
        rcases lt_or_eq_of_le hkm with hlt | heq
        · have h9 := hless k hk2 hlt f hf
          have h10 : 0 ≤ (k : ℝ) * κ1 := mul_nonneg (Nat.cast_nonneg _) hκ10.le
          have h11 : κ ≤ μ - η := min_le_right _ _
          linarith
        · have h9 := hmax k hk2 f hf
          have h10 : κ ≤ κ1 := min_le_left _ _
          have h11 : η - (k : ℝ) * κ1 = -κ1 := by
            rw [heq, hκ1]
            have := hm1.ne'
            field_simp
            ring
          linarith
      have h12 := mul_le_mul_of_nonneg_right h8 (hY0 q)
      have e5 : -κ * Y q = -(κ * Y q) := by ring
      linarith
    have h13 := h3.trans h6
    have h14 : exp (-(κ * Y q)) = exp (-(κ / 2) * Y q) * exp (-(κ / 2 * Y q)) := by
      rw [← exp_add]; congr 1; ring
    rw [h14] at h13
    have h15 : exp (-(κ / 2) * Y q) * 1
        ≤ exp (-(κ / 2) * Y q) * (K2 ^ k * exp (-(κ / 2 * Y q))) := by
      rw [mul_one]
      refine h13.trans (le_of_eq ?_)
      ring
    have h16 := le_of_mul_le_mul_left h15 (exp_pos _)
    linarith
  -- the covering
  obtain ⟨Y1, h1⟩ := hshort
  refine ⟨Y1, fun Y hY x => ?_⟩
  have hdetne : LinearMap.det (T Y) ≠ 0 := abs_pos.1 (hdetpos Y)
  set c : Fin m → ℝ := fun u => if u = u0 then 4 / w Y * x else 1 with hc
  obtain ⟨z, hz⟩ := hcov (T Y) hdetne (lam Y) (hlam0 Y) (h1 Y hY) c
  have hone : C * |LinearMap.det (T Y)| / lam Y ^ (m - 1) = 1 := by
    rw [hlampow, div_self (mul_pos hC0 (hdetpos Y)).ne']
  rw [hone] at hz
  have hcomp : ∀ u, |c u - T Y (fun v => (z v : ℝ)) u| ≤ 1 := by
    intro u
    have h := norm_le_pi_norm (c - T Y (fun v => (z v : ℝ))) u
    rw [Real.norm_eq_abs, Pi.sub_apply] at h
    exact h.trans hz
  set γ : Fin m → ℚ := fun u => (z u : ℚ) / (g Y u : ℚ) with hγ
  have hγR : ∀ u, (γ u : ℝ) = (z u : ℝ) / g Y u := by
    intro u; simp only [hγ]; push_cast; ring
  refine ⟨γ, fun i => ?_, ?_, fun u => ?_⟩
  · have h2 : InLat (g Y (a i)) (γ (a i)) := by
      refine ⟨z (a i), ?_⟩
      have : (g Y (a i) : ℚ) ≠ 0 := by exact_mod_cast (hg0 _ _).ne'
      simp only [hγ]
      rw [div_mul_cancel₀ _ this]
    exact h2.mono (hgdvd Y i)
  · have h2 := hcomp u0
    rw [hTa0, ← hγR] at h2
    simp only [hc, if_true] at h2
    rw [← mul_sub, abs_mul, abs_of_pos (div_pos four_pos (hw0 _))] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg (hw0 Y).le four_pos.le)
    have e : w Y / 4 * (4 / w Y * |x - (γ u0 : ℝ)|) = |x - (γ u0 : ℝ)| := by
      have := (hw0 Y).ne'
      field_simp
    rw [e, mul_one] at h3
    exact h3
  · by_cases hu : u = u0
    · rw [hu, sub_self]
      exact ⟨le_rfl, (hδ0 Y).le⟩
    have h2 := hcomp u
    rw [hTa _ _ u hu, ← hγR, ← hγR] at h2
    simp only [hc, if_neg hu] at h2
    rw [abs_sub_le_iff] at h2
    have hd := hδ0 Y
    have e : 2 / δ Y * ((γ u0 : ℝ) - γ u) = 2 * ((γ u0 : ℝ) - γ u) / δ Y := by ring
    rw [e] at h2
    have h3 : 0 ≤ 2 * ((γ u0 : ℝ) - γ u) / δ Y := by linarith [h2.1]
    have h4 : 2 * ((γ u0 : ℝ) - γ u) / δ Y ≤ 2 := by linarith [h2.2]
    rw [le_div_iff₀ hd, zero_mul] at h3
    rw [div_le_iff₀ hd] at h4
    show 0 ≤ (γ u0 : ℝ) - γ u ∧ (γ u0 : ℝ) - γ u ≤ δ Y
    exact ⟨by linarith, by linarith⟩

end TwoPrimesFlag
