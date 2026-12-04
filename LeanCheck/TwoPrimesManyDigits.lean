import LeanCheck.TwoPrimesManyChanges
import LeanCheck.TwoPrimesDigits

/-!
# TwoPrimes: Theorem 6.17 and Corollary 6.18 for the digits

* `more_changes`, `more_nonzero` — Theorem 6.17 of the article; for bases with no common prime
  (where `gAll` is `1`) it is Theorem 6.13.
* `many_changes_of_exponent`, `many_nonzero_of_exponent` — if `|ξ - z/q| ≥ c q^(-μ)` for all
  `q ≥ 1` with `μ λ < 1`, then every late window holds more than `K` changes, and non-zero digits.
* `dc_ratio_atTop`, `nz_ratio_atTop` — then the number of changes (of non-zero digits) of all the
  bases up to the place `n`, divided by `log n`, tends to infinity: Corollary 6.18.

The subspace theorem is the **hypothesis** `SubspaceThm`.
-/

namespace TwoPrimesFlag

open Finset Real Filter TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

variable {s : ℕ}

/-- **Theorem 6.17, digit changes.** -/
theorem more_changes (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (R : ℝ) (hR : 1 < R) (habove : Above l R)
    (K : ℕ) (β : ℝ) (hβR : β < R) (P : ℝ) (hP : ∀ i, (l i : ℝ) ≤ P) :
    ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ ξ : ℝ, ∀ F : Finset (Fin s × ℕ), F.card ≤ K →
      (∀ (i : Fin s) (k : ℕ), Y < (k : ℝ) * log (l i) → (k : ℝ) * log (l i) ≤ R * Y →
        digit (l i) ξ k ≠ digit (l i) ξ (k + 1) → (i, k) ∈ F) →
      ∃ z : ℤ, |ξ - (z : ℝ) / ((Lc l : ℝ) * gAll l (R * Y))| ≤ P * exp (-(β * Y)) := by
  obtain ⟨Y0, h⟩ := more_marks l hl hs hST (Lc l) (Lc_ne_zero l hl) R hR habove K β hβR P hP
  refine ⟨max Y0 0, fun Y hY ξ F hF hmem => ?_⟩
  have hY0 : 0 ≤ Y := le_trans (le_max_right _ _) hY
  refine h Y (le_trans (le_max_left _ _) hY) ξ (fun i => alphaDC (l i) ξ)
    (fun i => approxDC (hl i) ξ) (fun i n => inLat_approx l hl i (approxDC (hl i) ξ) n) F hF ?_
  intro i j h1 h2 h0
  have hj : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h3 | h3
    · rw [h3, Nat.cast_zero, zero_mul] at h1
      exact absurd h1 (not_lt.2 hY0)
    · exact h3
  refine hmem i j h1 h2 fun heq => h0 ?_
  rw [alphaDC_sub (hl i) ξ hj, ← heq, sub_self, Int.cast_zero, zero_div]

/-- **Theorem 6.17, non-zero digits.** -/
theorem more_nonzero (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (R : ℝ) (hR : 1 < R) (habove : Above l R)
    (K : ℕ) (β : ℝ) (hβR : β < R) (P : ℝ) (hP : ∀ i, (l i : ℝ) ≤ P) :
    ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ ξ : ℝ, ∀ F : Finset (Fin s × ℕ), F.card ≤ K →
      (∀ (i : Fin s) (k : ℕ), Y < (k : ℝ) * log (l i) → (k : ℝ) * log (l i) ≤ R * Y →
        digit (l i) ξ k ≠ 0 → (i, k) ∈ F) →
      ∃ z : ℤ, |ξ - (z : ℝ) / (gAll l (R * Y) : ℝ)| ≤ P * exp (-(β * Y)) := by
  obtain ⟨Y0, h⟩ := more_marks l hl hs hST 1 one_ne_zero R hR habove K β hβR P hP
  refine ⟨max Y0 0, fun Y hY ξ F hF hmem => ?_⟩
  have hY0 : 0 ≤ Y := le_trans (le_max_right _ _) hY
  have hlat : ∀ (i : Fin s) (n : ℕ), InLat (1 * l i ^ n) (alphaNZ (l i) ξ n) := by
    intro i n
    refine ⟨⌊ξ * (l i : ℝ) ^ n⌋, ?_⟩
    have h0 : ((l i : ℚ)) ^ n ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (show l i ≠ 0 by have := hl i; omega))
    simp only [alphaNZ, one_mul, Nat.cast_pow]
    rw [div_mul_cancel₀ _ h0]
  obtain ⟨z, hz⟩ := h Y (le_trans (le_max_left _ _) hY) ξ (fun i => alphaNZ (l i) ξ)
    (fun i => approxNZ (hl i) ξ) hlat F hF (by
      intro i j h1 h2 h0
      have hj : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h3 | h3
        · rw [h3, Nat.cast_zero, zero_mul] at h1
          exact absurd h1 (not_lt.2 hY0)
        · exact h3
      refine hmem i j h1 h2 fun heq => h0 ?_
      rw [alphaNZ_sub (hl i) ξ hj, heq, Int.cast_zero, zero_div])
  refine ⟨z, ?_⟩
  rwa [Nat.cast_one, one_mul] at hz

/-- The size of the common grid. -/
lemma gAll_le {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) (hs : 0 < s) {Y : ℝ} (hY : 0 ≤ Y) :
    (gAll l Y : ℝ) ≤ exp (lamAll l * Y) := by
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, mem_univ _⟩
  obtain ⟨C, hC⟩ := log_gcdA hl (univ : Finset (Fin s)) hne
  have h1 := (hC Y hY).2
  have hg : (0 : ℝ) < gAll l Y := by exact_mod_cast gcdA_pos hl univ hne Y
  have e : lamAll l = lam l univ hne := dif_pos hne
  rw [← exp_log hg, exp_le_exp, e]
  exact h1

/-- The step from the distance to the grid to the number of marks. -/
lemma far_from_grid {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) (hs : 0 < s) (L : ℕ) (hL : L ≠ 0)
    {ξ μ c R β P : ℝ} (hμ0 : 0 ≤ μ) (hc : 0 < c)
    (hexp : ∀ q : ℕ, 1 ≤ q → ∀ z : ℤ, c * (q : ℝ) ^ (-μ) ≤ |ξ - (z : ℝ) / (q : ℝ)|)
    (hR : 0 ≤ R) (hβ : μ * lamAll l * R < β) :
    ∀ᶠ Y in atTop, ∀ z : ℤ,
      P * exp (-(β * Y)) < |ξ - (z : ℝ) / ((L : ℝ) * gAll l (R * Y))| := by
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, mem_univ _⟩
  have hLR : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  set d : ℝ := β - μ * lamAll l * R with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have htend : Tendsto (fun Y : ℝ => P * exp (-(d * Y))) atTop (nhds (P * 0)) :=
    (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hd0)).const_mul P
  rw [mul_zero] at htend
  have hlim : 0 < c * (L : ℝ) ^ (-μ) := mul_pos hc (rpow_pos_of_pos hLR _)
  filter_upwards [htend.eventually_lt_const hlim, eventually_ge_atTop (0 : ℝ)] with Y h1 hY0 z
  have hg0 : 0 < gAll l (R * Y) := gcdA_pos hl univ hne (R * Y)
  have hq : 1 ≤ L * gAll l (R * Y) := Nat.one_le_iff_ne_zero.2 (mul_ne_zero hL hg0.ne')
  have h2 := hexp (L * gAll l (R * Y)) hq z
  rw [Nat.cast_mul] at h2
  refine lt_of_lt_of_le ?_ h2
  have hgR : (0 : ℝ) < gAll l (R * Y) := by exact_mod_cast hg0
  have h3 : exp (-(μ * lamAll l * R * Y)) ≤ (gAll l (R * Y) : ℝ) ^ (-μ) := by
    have h4 := gAll_le hl hs (mul_nonneg hR hY0)
    have h5 := rpow_le_rpow_of_nonpos hgR h4 (show -μ ≤ 0 by linarith)
    rw [← exp_mul] at h5
    refine le_trans (le_of_eq ?_) h5
    congr 1; ring
  have h6 : P * exp (-(β * Y)) = P * exp (-(d * Y)) * exp (-(μ * lamAll l * R * Y)) := by
    rw [mul_assoc, ← exp_add]; congr 2; rw [hd]; ring
  rw [h6, mul_rpow hLR.le hgR.le, ← mul_assoc]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right h1 (exp_pos _)) ?_
  exact mul_le_mul_of_nonneg_left h3 hlim.le

/-- A `β` which can be used: between `1`, `μ λ R` and `R`. -/
lemma exists_beta {μ lc R : ℝ} (hR : 1 < R) (h : μ * lc < 1) :
    ∃ β : ℝ, 1 < β ∧ μ * lc * R < β ∧ β < R := by
  have h1 : μ * lc * R < R := by
    have := mul_lt_mul_of_pos_right h (lt_trans one_pos hR)
    rwa [one_mul] at this
  have h2 : max 1 (μ * lc * R) < R := max_lt hR h1
  refine ⟨(max 1 (μ * lc * R) + R) / 2, ?_, ?_, ?_⟩
  · have := le_max_left 1 (μ * lc * R); linarith
  · have := le_max_right 1 (μ * lc * R); linarith
  · linarith

/-- **Corollary 6.18, digit changes in a window.** -/
theorem many_changes_of_exponent (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (ξ μ c : ℝ) (hμ0 : 0 ≤ μ) (hμ : μ * lamAll l < 1)
    (hc : 0 < c)
    (hexp : ∀ q : ℕ, 1 ≤ q → ∀ z : ℤ, c * (q : ℝ) ^ (-μ) ≤ |ξ - (z : ℝ) / (q : ℝ)|)
    (R : ℝ) (hR : 1 < R) (habove : Above l R) (K : ℕ) :
    ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ F : Finset (Fin s × ℕ), F.card ≤ K →
      ¬ ∀ (i : Fin s) (k : ℕ), Y < (k : ℝ) * log (l i) → (k : ℝ) * log (l i) ≤ R * Y →
        digit (l i) ξ k ≠ digit (l i) ξ (k + 1) → (i, k) ∈ F := by
  have hs0 : 0 < s := by omega
  obtain ⟨β, hβ1, hβ2, hβR⟩ := exists_beta (μ := μ) (lc := lamAll l) hR hμ
  set P : ℝ := ∑ i, (l i : ℝ) with hP
  have hPb : ∀ i, (l i : ℝ) ≤ P := fun i =>
    single_le_sum (f := fun i => (l i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
  obtain ⟨Y1, h1⟩ := more_changes l hl hs hST R hR habove K β hβR P hPb
  have h2 := far_from_grid (P := P) hl hs0 (Lc l) (Lc_ne_zero l hl) hμ0 hc hexp
    (le_of_lt (lt_trans one_pos hR)) hβ2
  obtain ⟨Y2, h3⟩ := eventually_atTop.1 h2
  refine ⟨max Y1 Y2, fun Y hY F hF hall => ?_⟩
  obtain ⟨z, hz⟩ := h1 Y (le_trans (le_max_left _ _) hY) ξ F hF hall
  exact absurd hz (not_le.2 (h3 Y (le_trans (le_max_right _ _) hY) z))

/-- **Corollary 6.18, non-zero digits in a window.** -/
theorem many_nonzero_of_exponent (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (ξ μ c : ℝ) (hμ0 : 0 ≤ μ) (hμ : μ * lamAll l < 1)
    (hc : 0 < c)
    (hexp : ∀ q : ℕ, 1 ≤ q → ∀ z : ℤ, c * (q : ℝ) ^ (-μ) ≤ |ξ - (z : ℝ) / (q : ℝ)|)
    (R : ℝ) (hR : 1 < R) (habove : Above l R) (K : ℕ) :
    ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ F : Finset (Fin s × ℕ), F.card ≤ K →
      ¬ ∀ (i : Fin s) (k : ℕ), Y < (k : ℝ) * log (l i) → (k : ℝ) * log (l i) ≤ R * Y →
        digit (l i) ξ k ≠ 0 → (i, k) ∈ F := by
  have hs0 : 0 < s := by omega
  obtain ⟨β, hβ1, hβ2, hβR⟩ := exists_beta (μ := μ) (lc := lamAll l) hR hμ
  set P : ℝ := ∑ i, (l i : ℝ) with hP
  have hPb : ∀ i, (l i : ℝ) ≤ P := fun i =>
    single_le_sum (f := fun i => (l i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
  obtain ⟨Y1, h1⟩ := more_nonzero l hl hs hST R hR habove K β hβR P hPb
  have h2 := far_from_grid (P := P) hl hs0 1 one_ne_zero hμ0 hc hexp
    (le_of_lt (lt_trans one_pos hR)) hβ2
  obtain ⟨Y2, h3⟩ := eventually_atTop.1 h2
  refine ⟨max Y1 Y2, fun Y hY F hF hall => ?_⟩
  obtain ⟨z, hz⟩ := h1 Y (le_trans (le_max_left _ _) hY) ξ F hF hall
  have h4 := h3 Y (le_trans (le_max_right _ _) hY) z
  rw [Nat.cast_one, one_mul] at h4
  exact absurd hz (not_le.2 h4)

/-- If every late window holds more than `K` marks, for every `K`, then the number of marks up to
the place `n`, divided by `log n`, tends to infinity. -/
lemma ratio_atTop (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 0 < s) (m : Fin s → ℕ → Prop)
    [∀ i, DecidablePred (m i)] (R : ℝ) (hR : 1 < R)
    (h : ∀ K : ℕ, ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ F : Finset (Fin s × ℕ), F.card ≤ K →
      ¬ ∀ (i : Fin s) (k : ℕ), Y < (k : ℝ) * log (l i) → (k : ℝ) * log (l i) ≤ R * Y →
        m i k → (i, k) ∈ F) :
    Tendsto (fun n : ℕ => (∑ i, (((Icc 1 n).filter (m i)).card : ℝ)) / log n) atTop atTop := by
  classical
  refine tendsto_atTop.2 fun B => ?_
  have hlogR : 0 < log R := log_pos hR
  set K : ℕ := ⌈2 * log R * max B 0⌉₊ with hK
  obtain ⟨Y0, hY0⟩ := h K
  set Y1 : ℝ := max Y0 1 with hY1
  have hY11 : 1 ≤ Y1 := le_max_right _ _
  have hY10 : 0 < Y1 := lt_of_lt_of_le one_pos hY11
  set i0 : Fin s := ⟨0, hs⟩ with hi0
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨i0, mem_univ _⟩
  set a : ℝ := univ.inf' hne fun i => log (l i) with ha
  have ha0 : 0 < a := by
    refine (Finset.lt_inf'_iff _).2 fun i _ => log_pos ?_
    exact_mod_cast (show 1 < l i by have := hl i; omega)
  have hale : ∀ i, a ≤ log (l i) := fun i => inf'_le (fun i => log (l i)) (mem_univ i)
  -- at least `K + 1` marks in each of the windows `(Y1 R^j, Y1 R^(j+1)]`
  have hwin : ∀ (n J : ℕ), Y1 * R ^ J ≤ a * n →
      J * (K + 1) ≤ ∑ i, ((Icc 1 n).filter (m i)).card := by
    intro n J hJ
    set W : ℕ → Finset (Fin s × ℕ) := fun j =>
      (univ.sigma fun i => (Icc 1 n).filter (m i)).image (fun x => (x.1, x.2)) |>.filter
        fun x => Y1 * R ^ j < (x.2 : ℝ) * log (l x.1) ∧ (x.2 : ℝ) * log (l x.1) ≤ Y1 * R ^ (j + 1)
      with hW
    set T : Finset (Fin s × ℕ) := (univ.sigma fun i => (Icc 1 n).filter (m i)).image
      (fun x => (x.1, x.2)) with hT
    have hTcard : T.card ≤ ∑ i, ((Icc 1 n).filter (m i)).card := by
      refine card_image_le.trans (le_of_eq ?_)
      rw [card_sigma]
    have hWK : ∀ j ∈ range J, K + 1 ≤ (W j).card := by
      intro j hj
      by_contra hlt
      have hle : (W j).card ≤ K := by omega
      have hYj : Y0 ≤ Y1 * R ^ j := by
        refine le_trans (le_max_left Y0 1) (le_mul_of_one_le_right hY10.le (one_le_pow₀ hR.le))
      refine hY0 _ hYj (W j) hle fun i k h1 h2 h3 => ?_
      have h4 : Y1 * R ^ j * R = Y1 * R ^ (j + 1) := by rw [pow_succ]; ring
      have h5 : (k : ℝ) * log (l i) ≤ Y1 * R ^ (j + 1) := by
        rw [← h4, mul_comm _ R]; exact h2
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h6 | h6
        · rw [h6, Nat.cast_zero, zero_mul] at h1
          exact absurd h1 (not_lt.2 (mul_nonneg hY10.le (pow_nonneg (by linarith) _)))
        · exact h6
      have hkn : k ≤ n := by
        have h7 : Y1 * R ^ (j + 1) ≤ Y1 * R ^ J :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR.le (mem_range.1 hj)) hY10.le
        have h8 : (k : ℝ) * a ≤ (n : ℝ) * a := by
          have h9 : (k : ℝ) * a ≤ (k : ℝ) * log (l i) :=
            mul_le_mul_of_nonneg_left (hale i) (Nat.cast_nonneg _)
          have h10 := h9.trans (h5.trans (h7.trans hJ))
          rwa [mul_comm a] at h10
        exact_mod_cast le_of_mul_le_mul_right h8 ha0
      refine mem_filter.2 ⟨mem_image.2 ⟨⟨i, k⟩, mem_sigma.2 ⟨mem_univ _,
        mem_filter.2 ⟨mem_Icc.2 ⟨hk1, hkn⟩, h3⟩⟩, rfl⟩, h1, h5⟩
    have hdisj : (↑(range J) : Set ℕ).PairwiseDisjoint W := by
      intro j _ j' _ hne'
      refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨_, h1, h2⟩ := mem_filter.1 hx
      obtain ⟨_, h3, h4⟩ := mem_filter.1 hx'
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have : Y1 * R ^ (j + 1) ≤ Y1 * R ^ j' :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR.le hlt) hY10.le
        linarith
      · have : Y1 * R ^ (j' + 1) ≤ Y1 * R ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR.le hlt) hY10.le
        linarith
    have h1 : ∑ j ∈ range J, (W j).card = ((range J).biUnion W).card :=
      (card_biUnion hdisj).symm
    have h2 : (range J).biUnion W ⊆ T := biUnion_subset.2 fun j _ => filter_subset _ _
    have h3 : J * (K + 1) ≤ ∑ j ∈ range J, (W j).card := by
      have := sum_le_sum hWK
      rwa [sum_const, card_range, smul_eq_mul] at this
    exact h3.trans (h1.le.trans ((card_le_card h2).trans hTcard))
  -- the number of windows
  have hlogt : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, 2 * (log Y1 - log a + log R) ≤ log n ∧ 0 < log n :=
    (hlogt.eventually_ge_atTop _).and (hlogt.eventually_gt_atTop 0)
  filter_upwards [hev, eventually_ge_atTop 1] with n ⟨hn1, hn2⟩ hn3
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn3
  set x : ℝ := (log (a * n) - log Y1) / log R with hx
  have hlogan : log (a * n) = log a + log n := log_mul ha0.ne' hnR.ne'
  rcases lt_or_ge x 0 with hx0 | hx0
  · -- then `log n` is small, which is excluded
    exfalso
    have h1 : log (a * n) - log Y1 < 0 := by
      have := (div_lt_iff₀ hlogR).1 hx0
      rwa [zero_mul] at this
    rw [hlogan] at h1
    linarith
  set J : ℕ := ⌊x⌋₊ with hJ
  have hJle : Y1 * R ^ J ≤ a * n := by
    have h1 : (J : ℝ) ≤ x := Nat.floor_le hx0
    have h2 : (J : ℝ) * log R ≤ log (a * n) - log Y1 := (le_div_iff₀ hlogR).1 h1
    have h3 : log (Y1 * R ^ J) ≤ log (a * n) := by
      rw [log_mul hY10.ne' (pow_ne_zero _ (by linarith)), log_pow]
      linarith
    exact (log_le_log_iff (mul_pos hY10 (pow_pos (lt_trans one_pos hR) _))
      (mul_pos ha0 hnR)).1 h3
  have hcount := hwin n J hJle
  have hJlow : log n / (2 * log R) ≤ (J : ℝ) := by
    have h1 : x < (J : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : log (a * n) - log Y1 < ((J : ℝ) + 1) * log R := (div_lt_iff₀ hlogR).1 h1
    rw [hlogan] at h2
    rw [div_le_iff₀ (by linarith)]
    have e : ((J : ℝ) + 1) * log R = (J : ℝ) * log R + log R := by ring
    have e2 : (J : ℝ) * (2 * log R) = 2 * ((J : ℝ) * log R) := by ring
    linarith
  have hKB : max B 0 * (2 * log R) ≤ (K : ℝ) + 1 := by
    have h1 : 2 * log R * max B 0 ≤ (K : ℝ) := Nat.le_ceil _
    have e : max B 0 * (2 * log R) = 2 * log R * max B 0 := by ring
    linarith
  rw [le_div_iff₀ hn2]
  have h1 : (J : ℝ) * ((K : ℝ) + 1) ≤ ∑ i, (((Icc 1 n).filter (m i)).card : ℝ) := by
    exact_mod_cast hcount
  refine le_trans ?_ h1
  have h2 : max B 0 * log n ≤ (J : ℝ) * ((K : ℝ) + 1) := by
    have h3 : log n ≤ (J : ℝ) * (2 * log R) := (div_le_iff₀ (by linarith)).1 hJlow
    have h4 := mul_le_mul_of_nonneg_left h3 (le_max_right B 0)
    have h5 := mul_le_mul_of_nonneg_left hKB (Nat.cast_nonneg (α := ℝ) J)
    have e : max B 0 * ((J : ℝ) * (2 * log R)) = (J : ℝ) * (max B 0 * (2 * log R)) := by ring
    linarith
  exact le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn2.le) h2

/-- **Corollary 6.18**: the number of digit changes of all the bases, divided by `log n`, tends to
infinity. -/
theorem dc_ratio_atTop (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (ξ μ c : ℝ) (hμ0 : 0 ≤ μ) (hμ : μ * lamAll l < 1)
    (hc : 0 < c)
    (hexp : ∀ q : ℕ, 1 ≤ q → ∀ z : ℤ, c * (q : ℝ) ^ (-μ) ≤ |ξ - (z : ℝ) / (q : ℝ)|)
    (R : ℝ) (hR : 1 < R) (habove : Above l R) :
    Tendsto (fun n : ℕ => (∑ i, (DC (l i) ξ n : ℝ)) / log n) atTop atTop := by
  have hs0 : 0 < s := by omega
  exact ratio_atTop l hl hs0 (fun i k => digit (l i) ξ k ≠ digit (l i) ξ (k + 1)) R hR
    (fun K => many_changes_of_exponent l hl hs hST ξ μ c hμ0 hμ hc hexp R hR habove K)

/-- **Corollary 6.18**, non-zero digits. -/
theorem nz_ratio_atTop (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (ξ μ c : ℝ) (hμ0 : 0 ≤ μ) (hμ : μ * lamAll l < 1)
    (hc : 0 < c)
    (hexp : ∀ q : ℕ, 1 ≤ q → ∀ z : ℤ, c * (q : ℝ) ^ (-μ) ≤ |ξ - (z : ℝ) / (q : ℝ)|)
    (R : ℝ) (hR : 1 < R) (habove : Above l R) :
    Tendsto (fun n : ℕ => (∑ i, (NZ (l i) ξ n : ℝ)) / log n) atTop atTop := by
  have hs0 : 0 < s := by omega
  exact ratio_atTop l hl hs0 (fun i k => digit (l i) ξ k ≠ 0) R hR
    (fun K => many_nonzero_of_exponent l hl hs hST ξ μ c hμ0 hμ hc hexp R hR habove K)

/-- Some ratio is above the critical one, so that the last two statements need no choice of
`R`. -/
lemma exists_above {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s) :
    ∃ R : ℝ, 1 < R ∧ Above l R := by
  have hs0 : 0 < s := by omega
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs0⟩, mem_univ _⟩
  have hlc0 : 0 ≤ lamAll l := by
    rw [lamAll, dif_pos hne]; exact lam_nonneg l univ hne
  refine ⟨3, by norm_num, fun k hk f _ => ?_⟩
  have h1 : ∑ t, lamB l f t ≤ (k : ℝ) := by
    refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun t _ => ?_).trans (le_of_eq ?_)
    · unfold lamB
      split_ifs with h0
      · exact lam_le_one hl _ h0
      · exact zero_le_one
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

end TwoPrimesFlag
