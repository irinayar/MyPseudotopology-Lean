import LeanCheck.TwoPrimesCover

/-!
# TwoPrimes: the numbers with arbitrarily late empty windows are generic, and their dimension

For all bases and `R > 1`, with `E` the largest of the numbers
`∑ λ(blocks) - (number of blocks - 1) R` over the divisions of the bases into blocks:

* `generic_empty` — if `E > λ` of all the bases, the numbers with arbitrarily late windows
  `(Y, R Y]` of zero digits, farther than `P e^(-R Y)` from the common grid at the height `Y`,
  form a residual set (Theorems 6.11 (b) and 6.16 (b) of the article);
* `dim_far` — the irrational numbers of that set have Hausdorff dimension exactly `E / R`;
* `dim_empty_eq_changes`, `dim_empty_eq_nonzero` — in every case the numbers with arbitrarily
  late empty windows have Hausdorff dimension exactly `E / R` (Theorems 6.11 (c) and 6.16 (c)).

The subspace theorem is the **hypothesis** `SubspaceThm`, and the mass transference principle the
**hypothesis** `MassTransference`.
-/

namespace TwoPrimesFlag

open Finset Real Filter MeasureTheory TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio
open scoped ENNReal NNReal Topology

variable {s : ℕ}

/-- The numbers `∑ λ(blocks) - (number of blocks - 1) R` of the divisions into blocks. -/
def valuesE (l : Fin s → ℕ) (R : ℝ) : Set ℝ :=
  {x | ∃ k : ℕ, 1 ≤ k ∧ ∃ f : Fin s → Fin k, Function.Surjective f ∧
    x = (∑ t, lamB l f t) - ((k : ℝ) - 1) * R}

lemma lamB_one (l : Fin s → ℕ) (hs : 0 < s) (f : Fin s → Fin 1) :
    lamB l f 0 = lamAll l := by
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, mem_univ _⟩
  have h3 : (univ.filter fun j => f j = 0) = univ :=
    filter_true_of_mem fun _ _ => Subsingleton.elim _ _
  rw [lamB, lamAll, dif_pos hne, dif_pos (h3.symm ▸ hne)]
  congr 1

/-- A partition which attains the largest value, with as few blocks as possible. -/
theorem optimal (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 0 < s) (R : ℝ) (hR : 1 < R)
    (E0 : ℝ) (hE0 : E0 ∈ valuesE l R) (hgt : lamAll l < E0) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ a : Fin s → Fin m, Function.Surjective a ∧ ∃ E μ : ℝ,
      (∑ u, lamB l a u) - ((m : ℝ) - 1) * R = E ∧ E0 ≤ E ∧ E ≤ 1 ∧ 0 < μ ∧
      (∀ k, 1 ≤ k → ∀ f : Fin s → Fin k, Function.Surjective f →
        (∑ t, lamB l f t) - ((k : ℝ) - 1) * R ≤ E) ∧
      ∀ k, 1 ≤ k → k < m → ∀ f : Fin s → Fin k, Function.Surjective f →
        (∑ t, lamB l f t) - ((k : ℝ) - 1) * R ≤ E - μ := by
  classical
  have hlamB1 : ∀ (k : ℕ) (f : Fin s → Fin k) (t : Fin k), lamB l f t ≤ 1 := by
    intro k f t
    rw [lamB]
    split_ifs with h
    · exact lam_le_one hl _ h
    · exact zero_le_one
  have hks : ∀ (k : ℕ) (f : Fin s → Fin k), Function.Surjective f → k ≤ s := by
    intro k f hf
    simpa using Fintype.card_le_of_surjective f hf
  set val : (k : ℕ) → (Fin s → Fin k) → ℝ := fun k f =>
    (∑ t, lamB l f t) - ((k : ℝ) - 1) * R with hval
  set V : Finset ℝ := (Finset.Icc 1 s).biUnion fun k =>
    (univ.filter fun f : Fin s → Fin k => Function.Surjective f).image (val k) with hV
  have hmem : ∀ k, 1 ≤ k → ∀ f : Fin s → Fin k, Function.Surjective f → val k f ∈ V := by
    intro k hk f hf
    exact mem_biUnion.2 ⟨k, Finset.mem_Icc.2 ⟨hk, hks k f hf⟩,
      mem_image.2 ⟨f, mem_filter.2 ⟨mem_univ _, hf⟩, rfl⟩⟩
  have hE0V : E0 ∈ V := by
    obtain ⟨k, hk, f, hf, rfl⟩ := hE0
    exact hmem k hk f hf
  set E := V.max' ⟨E0, hE0V⟩ with hE
  have hE0E : E0 ≤ E := V.le_max' _ hE0V
  have hmax : ∀ k, 1 ≤ k → ∀ f : Fin s → Fin k, Function.Surjective f → val k f ≤ E :=
    fun k hk f hf => V.le_max' _ (hmem k hk f hf)
  have hex : ∃ k, 1 ≤ k ∧ ∃ f : Fin s → Fin k, Function.Surjective f ∧ val k f = E := by
    have h := V.max'_mem ⟨E0, hE0V⟩
    rw [← hE] at h
    obtain ⟨k, hk, h2⟩ := mem_biUnion.1 h
    obtain ⟨f, hf, h3⟩ := mem_image.1 h2
    exact ⟨k, (Finset.mem_Icc.1 hk).1, f, (mem_filter.1 hf).2, h3⟩
  set m := Nat.find hex with hm
  obtain ⟨hm1, a, ha, haE⟩ := Nat.find_spec hex
  rw [← hm] at hm1
  have hm2 : 2 ≤ m := by
    by_contra h
    have h1 : m = 1 := by omega
    have h2 : E = lamAll l := by
      have h3 : ∀ (k : ℕ) (f : Fin s → Fin k), k = 1 → val k f = lamAll l := by
        intro k f hk
        subst hk
        simp only [hval, Fin.sum_univ_one, lamB_one l hs, Nat.cast_one, sub_self, zero_mul,
          sub_zero]
      rw [← haE]
      exact h3 _ a h1
    linarith
  have hE1 : E ≤ 1 := by
    rw [← haE]
    have h1 : ∑ t, lamB l a t ≤ (Nat.find hex : ℝ) := by
      have h2 : ∑ t, lamB l a t ≤ ∑ _t : Fin (Nat.find hex), (1 : ℝ) :=
        sum_le_sum fun t _ => hlamB1 _ a t
      simpa using h2
    have h3 : (1 : ℝ) ≤ (Nat.find hex : ℝ) := by exact_mod_cast hm1
    have h4 : ((Nat.find hex : ℝ) - 1) * 1 ≤ ((Nat.find hex : ℝ) - 1) * R :=
      mul_le_mul_of_nonneg_left hR.le (by linarith)
    simp only [hval]
    linarith
  -- the gap below the partitions with fewer blocks
  set W : Finset ℝ := (Finset.Ico 1 m).biUnion fun k =>
    (univ.filter fun f : Fin s → Fin k => Function.Surjective f).image (val k) with hW
  have hWmem : ∀ k, 1 ≤ k → k < m → ∀ f : Fin s → Fin k, Function.Surjective f → val k f ∈ W := by
    intro k hk hkm f hf
    exact mem_biUnion.2 ⟨k, Finset.mem_Ico.2 ⟨hk, hkm⟩,
      mem_image.2 ⟨f, mem_filter.2 ⟨mem_univ _, hf⟩, rfl⟩⟩
  have hWlt : ∀ x ∈ W, x < E := by
    intro x hx
    obtain ⟨k, hk, h2⟩ := mem_biUnion.1 hx
    obtain ⟨f, hf, h3⟩ := mem_image.1 h2
    obtain ⟨hk1, hkm⟩ := Finset.mem_Ico.1 hk
    have hsur := (mem_filter.1 hf).2
    refine lt_of_le_of_ne (h3 ▸ hmax k hk1 f hsur) fun h => ?_
    exact Nat.find_min hex hkm ⟨hk1, f, hsur, h3.trans h⟩
  have hWne : W.Nonempty := by
    refine ⟨val 1 (fun _ => 0), hWmem 1 le_rfl (by omega) _ fun y => ⟨⟨0, hs⟩, ?_⟩⟩
    exact Subsingleton.elim _ _
  refine ⟨m, hm2, a, ha, E, E - W.max' hWne, haE, hE0E, hE1, ?_, hmax, fun k hk hkm f hf => ?_⟩
  · have := hWlt _ (W.max'_mem hWne)
    linarith
  · have h := W.le_max' _ (hWmem k hk hkm f hf)
    simp only [hval] at h
    linarith

/-- Near every point there is one which is farther than `r` from the grid `ℤ / M`. -/
lemma far_point {M : ℝ} (hM : 0 < M) (x0 : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr4 : r ≤ 1 / (4 * M)) :
    ∃ x : ℝ, x0 ≤ x ∧ x ≤ x0 + 2 * r ∧ ∀ q : ℤ, r ≤ |x - (q : ℝ) / M| := by
  by_cases h : ∀ q : ℤ, r ≤ |x0 - (q : ℝ) / M|
  · exact ⟨x0, le_rfl, by linarith, h⟩
  push Not at h
  obtain ⟨q0, hq0⟩ := h
  refine ⟨x0 + 2 * r, by linarith, le_rfl, fun q => ?_⟩
  have h1 := abs_lt.1 hq0
  by_cases hq : q = q0
  · rw [hq]
    refine le_trans ?_ (le_abs_self _)
    linarith [h1.1]
  have h2 : 1 / M ≤ |(q0 : ℝ) / M - (q : ℝ) / M| := by
    rw [← sub_div, abs_div, abs_of_pos hM]
    refine div_le_div_of_nonneg_right ?_ hM.le
    have h3 : q0 - q ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
    have h4 := Int.one_le_abs h3
    exact_mod_cast h4
  have h5 : 4 * r ≤ 1 / M := by
    have e : 1 / (4 * M) = 1 / M / 4 := by field_simp
    rw [e] at hr4
    linarith
  have h6 : |x0 + 2 * r - (q0 : ℝ) / M| ≤ 3 * r := by
    rw [abs_le]
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have h7 := abs_sub_le ((q0 : ℝ) / M) (x0 + 2 * r) ((q : ℝ) / M)
  rw [abs_sub_comm ((q0 : ℝ) / M) (x0 + 2 * r)] at h7
  linarith

/-- Almost every number is, from some height on, farther than `2 w` from the common grid. -/
lemma ae_far (M w : ℕ → ℝ) (L g a : ℝ) (hM1 : ∀ n, 1 ≤ M n) (hw : ∀ n, 0 < w n)
    (hML : ∀ n : ℕ, M n * w n ≤ L * exp (-(a * n))) (ha : 0 < a) (hL : 0 ≤ L)
    (hwt : Tendsto w atTop (𝓝 0)) :
    ∀ᵐ y : ℝ, ∀ᶠ n in atTop, ∀ q : ℤ, 2 * w n < |y - (q : ℝ) / M n| := by
  have key : ∀ A : ℕ, ∀ᵐ y : ℝ, |y| ≤ A →
      ∀ᶠ n in atTop, ∀ q : ℤ, 2 * w n < |y - (q : ℝ) / M n| := by
    intro A
    set Q : ℕ → ℤ := fun n => ⌈((A : ℝ) + 1) * M n⌉ with hQ
    set Bad : ℕ → Set ℝ := fun n =>
      ⋃ q ∈ Finset.Icc (-(Q n)) (Q n), Metric.closedBall ((q : ℝ) / M n) (2 * w n) with hBad
    have hM0 : ∀ n, 0 < M n := fun n => lt_of_lt_of_le one_pos (hM1 n)
    have hQ0 : ∀ n, 0 ≤ Q n := fun n =>
      Int.ceil_nonneg (mul_nonneg (by positivity) (hM0 n).le)
    have hvol : ∀ n, volume (Bad n)
        ≤ ENNReal.ofReal (4 * (2 * (A : ℝ) + 5) * L * exp (-(a * n))) := by
      intro n
      have h1 : volume (Bad n) ≤ ∑ q ∈ Finset.Icc (-(Q n)) (Q n),
          volume (Metric.closedBall ((q : ℝ) / M n) (2 * w n)) := measure_biUnion_finset_le _ _
      simp only [Real.volume_closedBall] at h1
      rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h1
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have h2 : ((Finset.Icc (-(Q n)) (Q n)).card : ℝ) ≤ (2 * (A : ℝ) + 5) * M n := by
        have h3 : (((Finset.Icc (-(Q n)) (Q n)).card : ℕ) : ℤ) = 2 * Q n + 1 := by
          rw [Int.card_Icc, Int.toNat_of_nonneg (by have := hQ0 n; omega)]
          ring
        have h4 : ((Finset.Icc (-(Q n)) (Q n)).card : ℝ) = 2 * (Q n : ℝ) + 1 := by
          exact_mod_cast h3
        have h5 := (Int.ceil_lt_add_one (((A : ℝ) + 1) * M n)).le
        have h6 := hM1 n
        rw [h4]
        simp only [hQ]
        have e : (2 * (A : ℝ) + 5) * M n = 2 * (((A : ℝ) + 1) * M n) + 3 * M n := by ring
        linarith
      refine (mul_le_mul_of_nonneg_right h2 (by have := hw n; linarith)).trans ?_
      have h7 := mul_le_mul_of_nonneg_left (hML n)
        (show (0 : ℝ) ≤ 4 * (2 * (A : ℝ) + 5) by positivity)
      have e1 : (2 * (A : ℝ) + 5) * M n * (2 * (2 * w n)) = 4 * (2 * (A : ℝ) + 5) * (M n * w n) := by
        ring
      have e2 : 4 * (2 * (A : ℝ) + 5) * (L * exp (-(a * n)))
          = 4 * (2 * (A : ℝ) + 5) * L * exp (-(a * n)) := by ring
      linarith
    have hsum : ∑' n, volume (Bad n) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hvol)
      have h1 : Summable fun n : ℕ => 4 * (2 * (A : ℝ) + 5) * L * exp (-(a * n)) := by
        refine Summable.mul_left _ ?_
        have h2 : (fun n : ℕ => exp (-(a * n))) = fun n : ℕ => exp (-a) ^ n := by
          funext n; rw [← exp_nat_mul]; congr 1; ring
        rw [h2]
        exact summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.2 (by linarith))
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg
        (mul_nonneg (by positivity) hL) (exp_pos _).le) h1]
      exact ENNReal.ofReal_ne_top
    have hlim := measure_limsup_atTop_eq_zero hsum
    have hae : ∀ᵐ y : ℝ, ∀ᶠ n in atTop, y ∉ Bad n := by
      rw [ae_iff]
      refine measure_mono_null (fun y hy => ?_) hlim
      rw [Set.mem_setOf_eq, not_eventually] at hy
      rw [limsup_eq_iInf_iSup_of_nat]
      simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion]
      intro N
      obtain ⟨n, hn, h⟩ := frequently_atTop.1 hy N
      exact ⟨n, hn, not_not.1 h⟩
    filter_upwards [hae] with y hy hyA
    have hw1 : ∀ᶠ n in atTop, w n ≤ 1 / 2 := hwt.eventually_le_const (by norm_num)
    filter_upwards [hy, hw1] with n hn hn1 q
    by_contra h
    have h1 : |y - (q : ℝ) / M n| ≤ 2 * w n := not_lt.1 h
    apply hn
    refine Set.mem_biUnion (x := q) ?_ (by rw [Metric.mem_closedBall, Real.dist_eq]; exact h1)
    have h2 : |(q : ℝ) / M n| ≤ (A : ℝ) + 1 := by
      have h3 := abs_sub_abs_le_abs_sub ((q : ℝ) / M n) y
      rw [abs_sub_comm] at h3
      linarith
    rw [abs_div, abs_of_pos (hM0 n), div_le_iff₀ (hM0 n)] at h2
    have h4 : |(q : ℝ)| ≤ (Q n : ℝ) := le_trans h2 (Int.le_ceil _)
    have h5 : |q| ≤ Q n := by exact_mod_cast h4
    exact Finset.mem_Icc.2 (abs_le.1 h5)
  have hall := ae_all_iff.2 key
  filter_upwards [hall] with y hy
  exact hy ⌈|y|⌉₊ (Nat.le_ceil _)

/-- **Genericity**, Theorems 6.11 (b) and 6.16 (b). -/
theorem generic_empty (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (R : ℝ) (hR : 1 < R)
    (h : ∃ E ∈ valuesE l R, lamAll l < E) : farSet l R ∈ residual ℝ := by
  classical
  obtain ⟨E0, hE0, hgt⟩ := h
  have hs0 : 0 < s := by omega
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs0⟩, mem_univ _⟩
  obtain ⟨m, hm, a, ha, E, μ, hEdef, hE0E, hE1, hμ, hmax, hless⟩ :=
    optimal l hl hs0 R hR E0 hE0 hgt
  have hlcE : lamAll l < E := lt_of_lt_of_le hgt hE0E
  have hlc0 : 0 ≤ lamAll l := by
    rw [lamAll, dif_pos hne]; exact lam_nonneg l univ hne
  set η : ℝ := min μ (E - lamAll l) / 2 with hη
  have hη0 : 0 < η := half_pos (lt_min hμ (by linarith))
  have hημ : η < μ := by
    have := min_le_left μ (E - lamAll l)
    rw [hη]; linarith
  have hEη : lamAll l < E - η := by
    have := min_le_right μ (E - lamAll l)
    rw [hη]; linarith
  have hEη0 : 0 < E - η := lt_of_le_of_lt hlc0 hEη
  set u0 : Fin m := ⟨0, by omega⟩ with hu0
  obtain ⟨Y1, hcover⟩ := block_cover l hl hs hST R hR hm a ha E μ η hEdef
    (fun k hk f hf => hmax k (by omega) f hf) (fun k hk hkm f hf => hless k (by omega) hkm f hf)
    hη0 hημ hEη hE1 u0
  set P : ℝ := ∑ i, (l i : ℝ) with hP
  have hPl : ∀ i, (l i : ℝ) ≤ P := fun i =>
    single_le_sum (f := fun i => (l i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
  have hP2 : 2 ≤ P := le_trans (by exact_mod_cast hl ⟨0, hs0⟩) (hPl ⟨0, hs0⟩)
  have hP0 : 0 < P := by linarith
  set M : ℝ → ℝ := fun Y => ((Lc l * gAll l Y : ℕ) : ℝ) with hMdef
  have hG0 : ∀ Y, 0 < gAll l Y := fun Y => gcdA_pos hl univ hne Y
  have hLc0 : 0 < Lc l := Nat.pos_of_ne_zero (Lc_ne_zero l hl)
  have hM0 : ∀ Y, 0 < M Y := fun Y => by
    simp only [hMdef]; exact_mod_cast Nat.mul_pos hLc0 (hG0 Y)
  set w : ℝ → ℝ := fun Y => exp (-((E - η) * Y)) with hw
  set δ : ℝ → ℝ := fun Y => exp (-(R * Y)) / (2 * P) with hδ
  set U : ℕ → Set ℝ := fun N => {ξ | ∃ Y : ℝ, (N : ℝ) ≤ Y ∧ ∃ γ : Fin m → ℚ,
    (∀ i, InLat (l i ^ ⌊Y / log (l i)⌋₊) (γ (a i))) ∧
    (∀ u, 0 ≤ (γ u0 : ℝ) - γ u ∧ (γ u0 : ℝ) - γ u ≤ δ Y) ∧
    (γ u0 : ℝ) < ξ ∧ ξ < γ u0 + δ Y ∧
    P * exp (-(R * Y)) < Metric.infDist ξ (Set.range fun q : ℤ => (q : ℝ) / M Y)} with hU
  have hUopen : ∀ N, IsOpen (U N) := by
    intro N
    rw [isOpen_iff_forall_mem_open]
    rintro ξ ⟨Y, hY, γ, h1, h2, h3, h4, h5⟩
    refine ⟨Set.Ioo (γ u0 : ℝ) (γ u0 + δ Y) ∩
      {x | P * exp (-(R * Y)) < Metric.infDist x (Set.range fun q : ℤ => (q : ℝ) / M Y)},
      fun x hx => ⟨Y, hY, γ, h1, h2, hx.1.1, hx.1.2, hx.2⟩,
      isOpen_Ioo.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt _)),
      ⟨h3, h4⟩, h5⟩
  have hUdense : ∀ N, Dense (U N) := by
    intro N
    rw [Metric.dense_iff]
    intro x0 r0 hr0
    have t1 : Tendsto (fun Y => w Y) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hEη0)
    have t2 : Tendsto (fun Y => (Lc l : ℝ) * exp (-((E - η - lamAll l) * Y))) atTop
        (𝓝 ((Lc l : ℝ) * 0)) :=
      (tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by linarith))).const_mul _
    have t3 : Tendsto (fun Y => P * exp (-((R - (E - η)) * Y))) atTop (𝓝 (P * 0)) :=
      (tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by linarith))).const_mul _
    rw [mul_zero] at t2 t3
    obtain ⟨Y, hYN, hY1, hY0, hwr, hMw, hPw⟩ :=
      ((eventually_ge_atTop (N : ℝ)).and ((eventually_ge_atTop Y1).and
        ((eventually_ge_atTop (0 : ℝ)).and ((t1.eventually_le_const (show 0 < r0 / 16 by
          linarith)).and ((t2.eventually_le_const (show (0 : ℝ) < 1 / 8 by norm_num)).and
          (t3.eventually_lt_const one_pos)))))).exists
    have hw0 : 0 < w Y := exp_pos _
    have hMle : M Y ≤ (Lc l : ℝ) * exp (lamAll l * Y) := by
      simp only [hMdef, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (gAll_le hl hs0 hY0) (Nat.cast_nonneg _)
    have hMwle : M Y * w Y ≤ 1 / 8 := by
      refine le_trans (mul_le_mul_of_nonneg_right hMle hw0.le) (le_trans (le_of_eq ?_) hMw)
      simp only [hw]
      rw [mul_assoc, ← exp_add]
      congr 2; ring
    set r : ℝ := min (r0 / 8) (1 / (4 * M Y)) with hr
    have hr0' : 0 ≤ r := le_min (by linarith) (div_nonneg zero_le_one (by have := hM0 Y; linarith))
    obtain ⟨x, hx1, hx2, hxfar⟩ := far_point (hM0 Y) x0 hr0' (min_le_right _ _)
    have hwr2 : 2 * w Y ≤ r := by
      refine le_min (by linarith) ?_
      rw [le_div_iff₀ (by have := hM0 Y; linarith)]
      have e : 2 * w Y * (4 * M Y) = 8 * (M Y * w Y) := by ring
      linarith
    obtain ⟨γ, hlat, hx0, hsp⟩ := hcover Y hY1 x
    have hδw : δ Y ≤ w Y / 4 := by
      have h1 : δ Y ≤ exp (-(R * Y)) / 4 :=
        div_le_div_of_nonneg_left (exp_pos _).le four_pos (by linarith)
      have h2 : exp (-(R * Y)) ≤ w Y :=
        exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hY0))
      linarith
    have hδ0 : 0 < δ Y := div_pos (exp_pos _) (by linarith)
    have hPw' : P * exp (-(R * Y)) < w Y := by
      have e : P * exp (-(R * Y)) = P * exp (-((R - (E - η)) * Y)) * w Y := by
        simp only [hw]
        rw [mul_assoc, ← exp_add]
        congr 2; ring
      rw [e]
      exact mul_lt_of_lt_one_left hw0 hPw
    set ξ : ℝ := (γ u0 : ℝ) + δ Y / 2 with hξ
    have hξx : |ξ - x| ≤ w Y / 2 := by
      have h1 := abs_le.1 hx0
      have h1' : -(w Y / 4) ≤ x - (γ u0 : ℝ) ∧ x - (γ u0 : ℝ) ≤ w Y / 4 := h1
      rw [abs_le, hξ]
      exact ⟨by linarith [h1'.2], by linarith [h1'.1]⟩
    have hξfar : P * exp (-(R * Y))
        < Metric.infDist ξ (Set.range fun q : ℤ => (q : ℝ) / M Y) := by
      refine lt_of_lt_of_le hPw' ?_
      refine (Metric.le_infDist (Set.range_nonempty _)).2 ?_
      rintro _ ⟨q, rfl⟩
      rw [Real.dist_eq]
      have h1 := hxfar q
      have h2 := abs_sub_le x ξ ((q : ℝ) / M Y)
      rw [abs_sub_comm x ξ] at h2
      linarith
    refine ⟨ξ, ?_, Y, hYN, γ, hlat, hsp, by rw [hξ]; linarith, by rw [hξ]; linarith, hξfar⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : r ≤ r0 / 8 := min_le_left _ _
    have h2 : |x - x0| ≤ 2 * r := by
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have h3 := abs_sub_le ξ x x0
    linarith
  have hres : ∀ N, U N ∈ residual ℝ := fun N => residual_of_dense_open (hUopen N) (hUdense N)
  refine mem_of_superset (countable_iInter_mem.2 hres) fun ξ hξ Y0 => ?_
  obtain ⟨Y, hY, γ, hlat, hsp, h3, h4, h5⟩ := Set.mem_iInter.1 hξ ⌈max Y0 0⌉₊
  have hY' : max Y0 0 ≤ Y := le_trans (Nat.le_ceil _) hY
  have hY0 : 0 ≤ Y := le_trans (le_max_right _ _) hY'
  refine ⟨Y, le_trans (le_max_left _ _) hY', fun i j h1 h2 => ?_, fun q => ?_⟩
  · have hsp' := hsp (a i)
    have e : δ Y + δ Y = exp (-(R * Y)) / P := by simp only [hδ]; field_simp; ring
    exact zero_digits (hl i) hY0 hR (hPl i) (hlat i) (by linarith [hsp'.1])
      (by linarith [hsp'.2]) h1 h2
  · refine lt_of_lt_of_le h5 ?_
    have := Metric.infDist_le_dist_of_mem (x := ξ)
      (Set.mem_range_self (f := fun q : ℤ => (q : ℝ) / M Y) q)
    rwa [Real.dist_eq] at this

/-- The lower bound for the numbers of `generic_empty`. -/
theorem dim_lower_far (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (hMT : MassTransference) (R : ℝ) (hR : 1 < R) (E0 : ℝ)
    (hE0 : E0 ∈ valuesE l R) (hgt : lamAll l < E0) :
    ENNReal.ofReal (E0 / R) ≤ dimH (farSet l R ∩ {y | Irrational y}) := by
  classical
  have hs0 : 0 < s := by omega
  have hR0 : 0 < R := by linarith
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs0⟩, mem_univ _⟩
  obtain ⟨m, hm, a, ha, E, μ, hEdef, hE0E, hE1, hμ, hmax, hless⟩ :=
    optimal l hl hs0 R hR E0 hE0 hgt
  have hlcE : lamAll l < E := lt_of_lt_of_le hgt hE0E
  have hlc0 : 0 ≤ lamAll l := by
    rw [lamAll, dif_pos hne]; exact lam_nonneg l univ hne
  have hE0' : 0 < E := lt_of_le_of_lt hlc0 hlcE
  refine le_trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hE0E hR0.le)) ?_
  -- every `d` below `E / R`
  have key : ∀ d : ℝ, 0 < d → d < E / R →
      ENNReal.ofReal d ≤ dimH (farSet l R ∩ {y | Irrational y}) := by
    intro d hd0 hd
    have hRd : R * d < E := by
      rw [lt_div_iff₀ hR0, mul_comm] at hd
      exact hd
    set η : ℝ := min (min μ (E - lamAll l)) (E - R * d) / 2 with hη
    have hη0 : 0 < η := half_pos (lt_min (lt_min hμ (by linarith)) (by linarith))
    have hmin1 : min (min μ (E - lamAll l)) (E - R * d) ≤ μ :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    have hmin2 : min (min μ (E - lamAll l)) (E - R * d) ≤ E - lamAll l :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    have hmin3 : min (min μ (E - lamAll l)) (E - R * d) ≤ E - R * d := min_le_right _ _
    have hημ : η < μ := by rw [hη]; linarith
    have hEη : lamAll l < E - η := by rw [hη]; linarith
    have hdE : R * d < E - η := by rw [hη]; linarith
    have hEη0 : 0 < E - η := lt_of_le_of_lt hlc0 hEη
    have hd1 : d < 1 := by
      refine lt_of_lt_of_le hd ?_
      rw [div_le_one hR0]; linarith
    set u0 : Fin m := ⟨0, by omega⟩ with hu0
    obtain ⟨Y1, hcover⟩ := block_cover l hl hs hST R hR hm a ha E μ η hEdef
      (fun k hk f hf => hmax k (by omega) f hf) (fun k hk hkm f hf => hless k (by omega) hkm f hf)
      hη0 hημ hEη hE1 u0
    set P : ℝ := ∑ i, (l i : ℝ) with hP
    have hPl : ∀ i, (l i : ℝ) ≤ P := fun i =>
      single_le_sum (f := fun i => (l i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
    have hP2 : 2 ≤ P := le_trans (by exact_mod_cast hl ⟨0, hs0⟩) (hPl ⟨0, hs0⟩)
    have hP0 : 0 < P := by linarith
    set M : ℕ → ℝ := fun n => ((Lc l * gAll l (n : ℝ) : ℕ) : ℝ) with hMdef
    have hG0 : ∀ Y, 0 < gAll l Y := fun Y => gcdA_pos hl univ hne Y
    have hLc0 : 0 < Lc l := Nat.pos_of_ne_zero (Lc_ne_zero l hl)
    have hM1 : ∀ n, 1 ≤ M n := fun n => by
      simp only [hMdef]; exact_mod_cast Nat.mul_pos hLc0 (hG0 _)
    set w : ℕ → ℝ := fun n => exp (-((E - η) * n)) with hw
    set δ : ℕ → ℝ := fun n => exp (-(R * n)) / (2 * P) with hδ
    have hw0 : ∀ n, 0 < w n := fun n => exp_pos _
    have hδ0 : ∀ n, 0 < δ n := fun n => div_pos (exp_pos _) (by linarith)
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hwt : Tendsto w atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (hnat.const_mul_atTop hEη0)
    have hδw : ∀ n, δ n ≤ w n / 4 := by
      intro n
      have h1 : δ n ≤ exp (-(R * n)) / 4 :=
        div_le_div_of_nonneg_left (exp_pos _).le four_pos (by linarith)
      have h2 : exp (-(R * n)) ≤ w n :=
        exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)))
      linarith
    set gu : ℕ → ℕ := fun n => gcdA l (univ.filter fun i => a i = u0) (n : ℝ) with hgu
    have hBne : (univ.filter fun i => a i = u0).Nonempty := by
      obtain ⟨i, hi⟩ := ha u0
      exact ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
    have hgu0 : ∀ n, 0 < gu n := fun n => gcdA_pos hl _ hBne _
    -- the admissible centres at the height `n`
    set Adm : ℕ → ℝ → Prop := fun n c0 => ∃ γ : Fin m → ℚ,
      (∀ i, InLat (l i ^ ⌊(n : ℝ) / log (l i)⌋₊) (γ (a i))) ∧
      (∀ u, 0 ≤ (γ u0 : ℝ) - γ u ∧ (γ u0 : ℝ) - γ u ≤ δ n) ∧
      (γ u0 : ℝ) = c0 ∧ ∀ q : ℤ, w n < |c0 - (q : ℝ) / M n| with hAdm
    set Bnd : ℕ → ℤ := fun n => ((n : ℤ) + 1) * gu n with hBnd
    set F : ℕ → Finset ℝ := fun n =>
      (((Finset.Icc (-(Bnd n)) (Bnd n)).image fun z : ℤ => (z : ℝ) / gu n).filter (Adm n)).image
        fun c0 => c0 + δ n / 2 with hF
    have hFmem : ∀ (n : ℕ) (γ : Fin m → ℚ),
        (∀ i, InLat (l i ^ ⌊(n : ℝ) / log (l i)⌋₊) (γ (a i))) →
        (∀ u, 0 ≤ (γ u0 : ℝ) - γ u ∧ (γ u0 : ℝ) - γ u ≤ δ n) →
        |(γ u0 : ℝ)| ≤ (n : ℝ) + 1 → (∀ q : ℤ, w n < |(γ u0 : ℝ) - (q : ℝ) / M n|) →
        (γ u0 : ℝ) + δ n / 2 ∈ F n := by
      intro n γ h1 h2 h3 h4
      refine mem_image.2 ⟨(γ u0 : ℝ), mem_filter.2 ⟨?_, γ, h1, h2, rfl, h4⟩, rfl⟩
      have hint : InLat (gu n) (γ u0) := by
        have h5 : InLat (1 * (univ.filter fun i => a i = u0).gcd
            fun i => l i ^ ⌊(n : ℝ) / log (l i)⌋₊) (γ u0) := by
          refine InLat.finset_gcd _ _ hBne fun i hi => ?_
          rw [one_mul, ← (mem_filter.1 hi).2]
          exact h1 i
        rwa [one_mul] at h5
      obtain ⟨z, hz⟩ := hint
      have hzR : (γ u0 : ℝ) * (gu n : ℝ) = (z : ℝ) := by
        have := congrArg (fun t : ℚ => (t : ℝ)) hz
        simpa using this
      have hguR : (0 : ℝ) < gu n := by exact_mod_cast hgu0 n
      refine mem_image.2 ⟨z, Finset.mem_Icc.2 (abs_le.1 ?_), by rw [← hzR, mul_div_cancel_right₀ _ hguR.ne']⟩
      have h5 : |(z : ℝ)| ≤ ((Bnd n : ℤ) : ℝ) := by
        rw [← hzR, abs_mul, Nat.abs_cast]
        simp only [hBnd]
        push_cast
        exact mul_le_mul_of_nonneg_right h3 hguR.le
      exact_mod_cast h5
    have hML : ∀ n : ℕ, M n * w n ≤ (Lc l : ℝ) * exp (-((E - η - lamAll l) * n)) := by
      intro n
      have h1 : M n ≤ (Lc l : ℝ) * exp (lamAll l * n) := by
        simp only [hMdef, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (gAll_le hl hs0 (Nat.cast_nonneg n)) (Nat.cast_nonneg _)
      refine (mul_le_mul_of_nonneg_right h1 (hw0 n).le).trans (le_of_eq ?_)
      simp only [hw]
      rw [mul_assoc, ← exp_add]
      congr 2; ring
    have hae := ae_far M w (Lc l : ℝ) 0 (E - η - lamAll l) hM1 hw0 hML (by linarith)
      (Nat.cast_nonneg _) hwt
    have hfull : ∀ᵐ y : ℝ, ∀ᶠ n in atTop, ∃ c ∈ F n, |y - c| < (δ n / 4) ^ d := by
      filter_upwards [hae] with y hy
      have hsmallw : ∀ᶠ n in atTop, w n * (8 * P) ^ d < (exp (-(R * n))) ^ d := by
        have h1 : Tendsto (fun n : ℕ => (8 * P) ^ d * exp (-((E - η - R * d) * n))) atTop
            (𝓝 ((8 * P) ^ d * 0)) :=
          (tendsto_exp_neg_atTop_nhds_zero.comp (hnat.const_mul_atTop (by linarith))).const_mul _
        rw [mul_zero] at h1
        filter_upwards [h1.eventually_lt_const one_pos] with n hn
        have e1 : (exp (-(R * n))) ^ d = exp (-(R * d * n)) := by
          rw [← exp_mul]; congr 1; ring
        have e2 : w n * (8 * P) ^ d
            = (8 * P) ^ d * exp (-((E - η - R * d) * n)) * exp (-(R * d * n)) := by
          simp only [hw]
          rw [mul_assoc, ← exp_add, mul_comm]
          congr 2; ring
        rw [e1, e2]
        exact mul_lt_of_lt_one_left (exp_pos _) hn
      filter_upwards [hy, hsmallw, hnat.eventually_ge_atTop Y1, hnat.eventually_ge_atTop |y|,
        hwt.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with n hyn hsn hn1 hny hwn
      obtain ⟨γ, hlat, hx, hsp⟩ := hcover (n : ℝ) hn1 y
      have hx' : |y - (γ u0 : ℝ)| ≤ w n / 4 := hx
      have hγabs : |(γ u0 : ℝ)| ≤ (n : ℝ) + 1 := by
        have h1 := abs_sub_abs_le_abs_sub (γ u0 : ℝ) y
        rw [abs_sub_comm] at h1
        linarith
      have hfar : ∀ q : ℤ, w n < |(γ u0 : ℝ) - (q : ℝ) / M n| := by
        intro q
        have h1 := hyn q
        have h2 := abs_sub_le y (γ u0 : ℝ) ((q : ℝ) / M n)
        have := hw0 n
        linarith
      refine ⟨(γ u0 : ℝ) + δ n / 2, hFmem n γ hlat hsp hγabs hfar, ?_⟩
      have h1 : |y - ((γ u0 : ℝ) + δ n / 2)| ≤ w n / 4 + δ n / 2 := by
        have h2 := abs_le.1 hx'
        have := hδ0 n
        rw [abs_le]; exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
      have h3 : w n < (δ n / 4) ^ d := by
        have e : δ n / 4 = exp (-(R * n)) / (8 * P) := by
          simp only [hδ]; field_simp; ring
        rw [e, div_rpow (exp_pos _).le (by positivity), lt_div_iff₀ (rpow_pos_of_pos
          (by positivity) _)]
        exact hsn
      have h4 := hδw n
      have := hw0 n
      linarith
    have hne' : ∀ᶠ n in atTop, (F n).Nonempty := by
      obtain ⟨y, hy⟩ := hfull.exists
      filter_upwards [hy] with n hn
      obtain ⟨c, hc, _⟩ := hn
      exact ⟨c, hc⟩
    have hρt : Tendsto (fun n => δ n / 4) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => exp (-(R * n))) atTop (𝓝 0) :=
        tendsto_exp_neg_atTop_nhds_zero.comp (hnat.const_mul_atTop hR0)
      have h2 := (h1.div_const (2 * P)).div_const 4
      simpa only [zero_div] using h2
    refine dim_of_heights hMT F (fun n => δ n / 4) (fun n => div_pos (hδ0 n) four_pos) hρt d hd0
      hd1 (farSet l R) hne' hfull fun y hy Y0 => ?_
    have hPw : ∀ᶠ n : ℕ in atTop, P * exp (-(R * n)) < w n / 2 := by
      have h1 : Tendsto (fun n : ℕ => P * exp (-((R - (E - η)) * n))) atTop (𝓝 (P * 0)) :=
        (tendsto_exp_neg_atTop_nhds_zero.comp (hnat.const_mul_atTop (by linarith))).const_mul _
      rw [mul_zero] at h1
      filter_upwards [h1.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn
      have e : P * exp (-(R * n)) = P * exp (-((R - (E - η)) * n)) * w n := by
        simp only [hw]
        rw [mul_assoc, ← exp_add]
        congr 2; ring
      rw [e]
      have := mul_lt_mul_of_pos_right hn (hw0 n)
      linarith
    obtain ⟨n, ⟨c, hc, hyc⟩, hnY, hnP⟩ := (hy.and_eventually
      ((hnat.eventually_ge_atTop (max Y0 0)).and hPw)).exists
    obtain ⟨c0, hc0, rfl⟩ := mem_image.1 hc
    obtain ⟨_, γ, hlat, hsp, hγ, hfar⟩ := mem_filter.1 hc0
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 := abs_lt.1 hyc
    have hd := hδ0 n
    have hlow : (γ u0 : ℝ) < y := by rw [hγ]; linarith [h1.1]
    have hhigh : y < (γ u0 : ℝ) + δ n := by rw [hγ]; linarith [h1.2]
    refine ⟨n, le_trans (le_max_left _ _) hnY, fun i j h2 h3 => ?_, fun q => ?_⟩
    · have hsp' := hsp (a i)
      have e : δ n + δ n = exp (-(R * n)) / P := by simp only [hδ]; field_simp; ring
      exact zero_digits (hl i) hn0 hR (hPl i) (hlat i) (by linarith [hsp'.1])
        (by linarith [hsp'.2]) h2 h3
    · have h4 := hfar q
      rw [← hγ] at h4
      have h5 := abs_sub_le (γ u0 : ℝ) y ((q : ℝ) / M n)
      have h6 : |(γ u0 : ℝ) - y| ≤ δ n := by
        rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
      have h7 := hδw n
      have h8 : w n / 2 < |y - (q : ℝ) / M n| := by
        have := hw0 n
        linarith
      exact lt_trans hnP h8
  -- let `d` tend to `E / R`
  have hER : 0 < E / R := div_pos hE0' hR0
  have hlim : Tendsto (fun d : ℝ => ENNReal.ofReal d) (𝓝[<] (E / R)) (𝓝 (ENNReal.ofReal (E / R))) :=
    (ENNReal.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_gt_nhds hER)] with d h1 h2
  exact key d h2 h1

/-- The lower bound which comes from the common grid alone. -/
theorem dim_lower_grid (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 0 < s) (hMT : MassTransference)
    (R : ℝ) (hR : 1 < R) (hlc : 0 < lamAll l) :
    ENNReal.ofReal (lamAll l / R) ≤ dimH {ξ : ℝ | ∀ Y0 : ℝ, ∃ Y : ℝ, Y0 ≤ Y ∧
      ∀ (i : Fin s) (j : ℕ), Y < (j : ℝ) * log (l i) → (j : ℝ) * log (l i) ≤ R * Y →
        digit (l i) ξ j = 0 ∧ digit (l i) ξ (j + 1) = 0} := by
  classical
  set Z : Set ℝ := {ξ : ℝ | ∀ Y0 : ℝ, ∃ Y : ℝ, Y0 ≤ Y ∧
    ∀ (i : Fin s) (j : ℕ), Y < (j : ℝ) * log (l i) → (j : ℝ) * log (l i) ≤ R * Y →
      digit (l i) ξ j = 0 ∧ digit (l i) ξ (j + 1) = 0} with hZ
  have hR0 : 0 < R := by linarith
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, mem_univ _⟩
  have hlc1 : lamAll l ≤ 1 := by
    rw [lamAll, dif_pos hne]; exact lam_le_one hl univ hne
  have key : ∀ d : ℝ, 0 < d → d < lamAll l / R → ENNReal.ofReal d ≤ dimH Z := by
    intro d hd0 hd
    have hRd : R * d < lamAll l := by
      rw [lt_div_iff₀ hR0, mul_comm] at hd
      exact hd
    have hd1 : d < 1 := by
      refine lt_of_lt_of_le hd ?_
      rw [div_le_one hR0]; linarith
    set P : ℝ := ∑ i, (l i : ℝ) with hP
    have hPl : ∀ i, (l i : ℝ) ≤ P := fun i =>
      single_le_sum (f := fun i => (l i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
    have hP2 : 2 ≤ P := le_trans (by exact_mod_cast hl ⟨0, hs⟩) (hPl ⟨0, hs⟩)
    have hP0 : 0 < P := by linarith
    set δ : ℕ → ℝ := fun n => exp (-(R * n)) / (2 * P) with hδ
    have hδ0 : ∀ n, 0 < δ n := fun n => div_pos (exp_pos _) (by linarith)
    set G : ℕ → ℕ := fun n => gAll l (n : ℝ) with hG
    have hG0 : ∀ n, 0 < G n := fun n => gcdA_pos hl univ hne _
    have hGR : ∀ n, (0 : ℝ) < G n := fun n => by exact_mod_cast hG0 n
    obtain ⟨C, hC⟩ := log_gcdA hl (univ : Finset (Fin s)) hne
    have hlcAll : lamAll l = lam l univ hne := dif_pos hne
    have hGlow : ∀ n : ℕ, 1 / (G n : ℝ) ≤ exp C * exp (-(lamAll l * n)) := by
      intro n
      have h1 := (hC n (Nat.cast_nonneg n)).1
      rw [← hlcAll] at h1
      have h2 : exp (lamAll l * n - C) ≤ (G n : ℝ) := by
        rw [← exp_log (hGR n), exp_le_exp]; exact h1
      rw [← exp_add, show C + -(lamAll l * n) = -(lamAll l * n - C) by ring, exp_neg, one_div]
      exact inv_anti₀ (exp_pos _) h2
    set Bnd : ℕ → ℤ := fun n => ((n : ℤ) + 1) * G n with hBnd
    set F : ℕ → Finset ℝ := fun n =>
      (Finset.Icc (-(Bnd n)) (Bnd n)).image fun z : ℤ => (z : ℝ) / G n + δ n / 2 with hF
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hfull : ∀ᵐ y : ℝ, ∀ᶠ n in atTop, ∃ c ∈ F n, |y - c| < (δ n / 4) ^ d := by
      refine Eventually.of_forall fun y => ?_
      have hs1 : ∀ᶠ n : ℕ in atTop,
          (exp C * exp (-(lamAll l * n)) + δ n / 2) * (8 * P) ^ d < (exp (-(R * n))) ^ d := by
        have h1 : Tendsto (fun n : ℕ => (8 * P) ^ d
            * (exp C * exp (-((lamAll l - R * d) * n)) + exp (-((R - R * d) * n)) / (4 * P)))
            atTop (𝓝 ((8 * P) ^ d * (exp C * 0 + 0 / (4 * P)))) := by
          refine Tendsto.const_mul _ (Tendsto.add (Tendsto.const_mul _ ?_) (Tendsto.div_const ?_ _))
          · exact tendsto_exp_neg_atTop_nhds_zero.comp (hnat.const_mul_atTop (by linarith))
          · refine tendsto_exp_neg_atTop_nhds_zero.comp (hnat.const_mul_atTop ?_)
            have : R * d < R := by
              have := mul_lt_mul_of_pos_left hd1 hR0
              rwa [mul_one] at this
            linarith
        rw [mul_zero, zero_div, add_zero, mul_zero] at h1
        filter_upwards [h1.eventually_lt_const one_pos] with n hn
        have e1 : (exp (-(R * n))) ^ d = exp (-(R * d * n)) := by
          rw [← exp_mul]; congr 1; ring
        have e2 : (exp C * exp (-(lamAll l * n)) + δ n / 2) * (8 * P) ^ d
            = (8 * P) ^ d * (exp C * exp (-((lamAll l - R * d) * n))
                + exp (-((R - R * d) * n)) / (4 * P)) * exp (-(R * d * n)) := by
          have a1 : exp (-(lamAll l * n))
              = exp (-((lamAll l - R * d) * n)) * exp (-(R * d * n)) := by
            rw [← exp_add]; congr 1; ring
          have a2 : exp (-(R * n)) = exp (-((R - R * d) * n)) * exp (-(R * d * n)) := by
            rw [← exp_add]; congr 1; ring
          have a3 : δ n / 2 = exp (-(R * n)) / (4 * P) := by
            simp only [hδ]; field_simp; ring
          rw [a3, a1, a2]; ring
        rw [e1, e2]
        exact mul_lt_of_lt_one_left (exp_pos _) hn
      filter_upwards [hs1, hnat.eventually_ge_atTop |y|] with n hn hny
      set z : ℤ := ⌊y * G n⌋ with hz
      have h1 : (z : ℝ) / G n ≤ y := by
        rw [div_le_iff₀ (hGR n)]; exact Int.floor_le _
      have h2 : y - (z : ℝ) / G n < 1 / G n := by
        have h3 := Int.lt_floor_add_one (y * G n)
        rw [← hz] at h3
        have h4 : y < ((z : ℝ) + 1) / G n := by
          rw [lt_div_iff₀ (hGR n)]; exact h3
        rw [add_div] at h4
        linarith
      have hzB : z ∈ Finset.Icc (-(Bnd n)) (Bnd n) := by
        have h3 := abs_le.1 hny
        refine Finset.mem_Icc.2 ⟨?_, ?_⟩
        · rw [hz, Int.le_floor]
          simp only [hBnd]
          push_cast
          have := mul_le_mul_of_nonneg_right (show -((n : ℝ) + 1) ≤ y by linarith [h3.1])
            (hGR n).le
          linarith
        · have h4 : (z : ℝ) ≤ ((Bnd n : ℤ) : ℝ) := by
            refine (Int.floor_le _).trans ?_
            simp only [hBnd]
            push_cast
            exact mul_le_mul_of_nonneg_right (by linarith [h3.2]) (hGR n).le
          exact_mod_cast h4
      refine ⟨(z : ℝ) / G n + δ n / 2, mem_image_of_mem _ hzB, ?_⟩
      have h5 : |y - ((z : ℝ) / G n + δ n / 2)| ≤ 1 / G n + δ n / 2 := by
        have h6 := hδ0 n
        have h7 : (0 : ℝ) ≤ 1 / G n := div_nonneg zero_le_one (hGR n).le
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      have h8 : exp C * exp (-(lamAll l * n)) + δ n / 2 < (δ n / 4) ^ d := by
        have e : δ n / 4 = exp (-(R * n)) / (8 * P) := by
          simp only [hδ]; field_simp; ring
        rw [e, div_rpow (exp_pos _).le (by positivity), lt_div_iff₀ (rpow_pos_of_pos
          (by positivity) _)]
        exact hn
      have := hGlow n
      linarith
    have hne' : ∀ᶠ n in atTop, (F n).Nonempty := by
      obtain ⟨y, hy⟩ := hfull.exists
      filter_upwards [hy] with n hn
      obtain ⟨c, hc, _⟩ := hn
      exact ⟨c, hc⟩
    have hρt : Tendsto (fun n => δ n / 4) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => exp (-(R * n))) atTop (𝓝 0) :=
        tendsto_exp_neg_atTop_nhds_zero.comp (hnat.const_mul_atTop hR0)
      have h2 := (h1.div_const (2 * P)).div_const 4
      simpa only [zero_div] using h2
    refine le_trans (dim_of_heights hMT F (fun n => δ n / 4) (fun n => div_pos (hδ0 n) four_pos)
      hρt d hd0 hd1 Z hne' hfull fun y hy Y0 => ?_) (dimH_mono Set.inter_subset_left)
    obtain ⟨n, ⟨c, hc, hyc⟩, hnY⟩ := (hy.and_eventually
      (hnat.eventually_ge_atTop (max Y0 0))).exists
    obtain ⟨z, _, rfl⟩ := mem_image.1 hc
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 := abs_lt.1 hyc
    have hd' := hδ0 n
    set γ : ℚ := (z : ℚ) / (G n : ℚ) with hγ
    have hγR : (γ : ℝ) = (z : ℝ) / G n := by simp only [hγ]; push_cast; ring
    refine ⟨n, le_trans (le_max_left _ _) hnY, fun i j h2 h3 => ?_⟩
    have hlat : InLat (l i ^ ⌊(n : ℝ) / log (l i)⌋₊) γ := by
      have h4 : InLat (G n) γ := by
        refine ⟨z, ?_⟩
        have : (G n : ℚ) ≠ 0 := by exact_mod_cast (hG0 n).ne'
        simp only [hγ]
        rw [div_mul_cancel₀ _ this]
      exact h4.mono (gcdA_dvd l univ (n : ℝ) (mem_univ i))
    have e : δ n + δ n = exp (-(R * n)) / P := by simp only [hδ]; field_simp; ring
    exact zero_digits (hl i) hn0 hR (hPl i) hlat (by rw [hγR]; linarith [h1.1])
      (by rw [hγR]; linarith [h1.2]) h2 h3
  have hlcR : 0 < lamAll l / R := div_pos hlc hR0
  have hlim : Tendsto (fun d : ℝ => ENNReal.ofReal d) (𝓝[<] (lamAll l / R))
      (𝓝 (ENNReal.ofReal (lamAll l / R))) :=
    (ENNReal.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_gt_nhds hlcR)] with d h1 h2
  exact key d h2 h1

/-- The largest value is at least `λ` of all the bases. -/
lemma lam_le_of_greatest (l : Fin s → ℕ) (hs : 0 < s) (R E : ℝ)
    (hE : IsGreatest (valuesE l R) E) : lamAll l ≤ E := by
  refine hE.2 ⟨1, le_rfl, fun _ => 0, fun y => ⟨⟨0, hs⟩, Subsingleton.elim _ _⟩, ?_⟩
  rw [Fin.sum_univ_one, lamB_one l hs, Nat.cast_one, sub_self, zero_mul, sub_zero]

/-- The lower bound in every case. -/
lemma dim_lower_empty (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (hMT : MassTransference) (R : ℝ) (hR : 1 < R) (E : ℝ)
    (hE : IsGreatest (valuesE l R) E) :
    ENNReal.ofReal (E / R) ≤ dimH {ξ : ℝ | ∀ Y0 : ℝ, ∃ Y : ℝ, Y0 ≤ Y ∧
      ∀ (i : Fin s) (j : ℕ), Y < (j : ℝ) * log (l i) → (j : ℝ) * log (l i) ≤ R * Y →
        digit (l i) ξ j = 0 ∧ digit (l i) ξ (j + 1) = 0} := by
  have hs0 : 0 < s := by omega
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs0⟩, mem_univ _⟩
  have hlc0 : 0 ≤ lamAll l := by
    rw [lamAll, dif_pos hne]; exact lam_nonneg l univ hne
  rcases lt_or_eq_of_le (lam_le_of_greatest l hs0 R E hE) with h | h
  · refine le_trans (dim_lower_far l hl hs hST hMT R hR E hE.1 h) (dimH_mono ?_)
    rintro ξ ⟨hξ, _⟩ Y0
    obtain ⟨Y, hY, h1, _⟩ := hξ Y0
    exact ⟨Y, hY, h1⟩
  · rcases lt_or_eq_of_le hlc0 with h0 | h0
    · rw [← h]
      exact dim_lower_grid l hl hs0 hMT R hR h0
    · rw [← h, ← h0, zero_div, ENNReal.ofReal_zero]
      exact zero_le

/-- **The dimension**, Theorems 6.11 (c) and 6.16 (c), digit changes. -/
theorem dim_empty_eq_changes (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (hMT : MassTransference) (R : ℝ) (hR : 1 < R) (E : ℝ)
    (hE : IsGreatest (valuesE l R) E) :
    dimH {ξ : ℝ | ∀ Y0 : ℝ, ∃ Y : ℝ, Y0 ≤ Y ∧ ∀ (i : Fin s) (j : ℕ), Y < (j : ℝ) * log (l i) →
        (j : ℝ) * log (l i) ≤ R * Y → digit (l i) ξ j = digit (l i) ξ (j + 1)}
      = ENNReal.ofReal (E / R) := by
  refine le_antisymm (dim_empty_changes l hl hs hST R hR E
    fun k hk f hf => hE.2 ⟨k, hk, f, hf, rfl⟩) ?_
  refine le_trans (dim_lower_empty l hl hs hST hMT R hR E hE) (dimH_mono ?_)
  intro ξ hξ Y0
  obtain ⟨Y, hY, h⟩ := hξ Y0
  exact ⟨Y, hY, fun i j h1 h2 => by rw [(h i j h1 h2).1, (h i j h1 h2).2]⟩

/-- **The dimension**, non-zero digits. -/
theorem dim_empty_eq_nonzero (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (hMT : MassTransference) (R : ℝ) (hR : 1 < R) (E : ℝ)
    (hE : IsGreatest (valuesE l R) E) :
    dimH {ξ : ℝ | ∀ Y0 : ℝ, ∃ Y : ℝ, Y0 ≤ Y ∧ ∀ (i : Fin s) (j : ℕ), Y < (j : ℝ) * log (l i) →
        (j : ℝ) * log (l i) ≤ R * Y → digit (l i) ξ j = 0}
      = ENNReal.ofReal (E / R) := by
  refine le_antisymm (dim_empty_nonzero l hl hs hST R hR E
    fun k hk f hf => hE.2 ⟨k, hk, f, hf, rfl⟩) ?_
  refine le_trans (dim_lower_empty l hl hs hST hMT R hR E hE) (dimH_mono ?_)
  intro ξ hξ Y0
  obtain ⟨Y, hY, h⟩ := hξ Y0
  exact ⟨Y, hY, fun i j h1 h2 => (h i j h1 h2).1⟩

/-- The irrational numbers of `generic_empty` have dimension exactly `E / R`. -/
theorem dim_far (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (hMT : MassTransference) (R : ℝ) (hR : 1 < R) (E : ℝ)
    (hE : IsGreatest (valuesE l R) E) (hgt : lamAll l < E) :
    dimH (farSet l R ∩ {y | Irrational y}) = ENNReal.ofReal (E / R) := by
  refine le_antisymm ?_ (dim_lower_far l hl hs hST hMT R hR E hE.1 hgt)
  refine le_trans (dimH_mono ?_) (dim_empty_nonzero l hl hs hST R hR E
    fun k hk f hf => hE.2 ⟨k, hk, f, hf, rfl⟩)
  rintro ξ ⟨hξ, _⟩ Y0
  obtain ⟨Y, hY, h1, _⟩ := hξ Y0
  exact ⟨Y, hY, fun i j h2 h3 => (h1 i j h2 h3).1⟩

end TwoPrimesFlag
