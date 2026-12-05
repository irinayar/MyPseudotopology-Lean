import LeanCheck.TwoPrimesCounted
import LeanCheck.TwoPrimesNoCommonMany

/-!
# TwoPrimes: a bound of higher order than `log n` (Corollary 6.26 of the article)

For bases with no common prime and every irrational `ξ`, the number of digit changes, and of
non-zero digits, of all the bases up to the place `n` is at least
`c log n * log log n / log log log n` from some place on, with `c` depending on the bases only.

The interval form of the quantitative subspace theorem is the **hypothesis** `IntervalThm`.
The statements here do not say that `c` or the place can be computed.
-/

namespace TwoPrimesFlag

open Finset Real Filter TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

variable {s : ℕ}

/-- The number of `j` with `y ≤ 3 ^ j < w * y`. -/
lemma card_pow_between (J : ℕ) (y w : ℝ) (hw : 1 ≤ w) :
    (((range J).filter fun j => y ≤ (3 : ℝ) ^ j ∧ (3 : ℝ) ^ j < w * y).card : ℝ)
      ≤ log w / log 3 + 1 := by
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have hlw : 0 ≤ log w / log 3 := div_nonneg (log_nonneg hw) h3.le
  set F := (range J).filter fun j => y ≤ (3 : ℝ) ^ j ∧ (3 : ℝ) ^ j < w * y with hF
  rcases F.eq_empty_or_nonempty with h0 | hne
  · rw [h0, card_empty, Nat.cast_zero]; linarith
  set a := F.min' hne with ha
  have haF := (mem_filter.1 (F.min'_mem hne)).2
  have hsub : F ⊆ Finset.Ico a (a + ⌊log w / log 3⌋₊ + 1) := by
    intro j hj
    have hj2 := (mem_filter.1 hj).2
    have haj : a ≤ j := F.min'_le j hj
    refine Finset.mem_Ico.2 ⟨haj, ?_⟩
    have hy0 : 0 < y := by
      by_contra h
      have h1 : w * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 h)
      exact absurd (lt_of_lt_of_le hj2.2 h1) (not_lt.2 (pow_nonneg (by norm_num) _))
    have h1 : (3 : ℝ) ^ j < w * (3 : ℝ) ^ a :=
      lt_of_lt_of_le hj2.2 (mul_le_mul_of_nonneg_left haF.1 (by linarith))
    have h2 := log_lt_log (pow_pos (by norm_num) _) h1
    rw [log_mul (by linarith) (pow_ne_zero _ (by norm_num)), log_pow, log_pow] at h2
    have h4 : ((j - a : ℕ) : ℝ) ≤ log w / log 3 := by
      rw [le_div_iff₀ h3, Nat.cast_sub haj]
      linarith
    have h5 := Nat.le_floor h4
    omega
  have h6 := card_le_card hsub
  rw [Nat.card_Ico] at h6
  have h7 : F.card ≤ ⌊log w / log 3⌋₊ + 1 := by omega
  have h8 : (F.card : ℝ) ≤ (⌊log w / log 3⌋₊ : ℝ) + 1 := by exact_mod_cast h7
  exact h8.trans (add_le_add (Nat.floor_le hlw) le_rfl)

/-- If, for every `K`, the late windows with at most `K` marks lie in boundedly many ranges of
heights, as in `counted`, then the marks up to the place `n` are at least
`c log n log log n / log log log n`. -/
lemma rate_atTop (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 0 < s) (m : Fin s → ℕ → Prop)
    [∀ i, DecidablePred (m i)] (C Y1 : ℝ) (hC : 0 < C)
    (h : ∀ K : ℕ, ∃ ys : Finset ℝ,
      (ys.card : ℝ) ≤ exp (C * ((K : ℝ) + 2) * log ((K : ℝ) + 2)) ∧
      ∀ Y : ℝ, Y1 ≤ Y → exp (C * ((K : ℝ) + 2) ^ 2) ≤ Y →
        (∀ y ∈ ys, ¬(y ≤ Y ∧ Y < C * ((K : ℝ) + 2) ^ 3 * y)) →
        ∀ F : Finset (Fin s × ℕ), F.card ≤ K →
          ¬ ∀ (i : Fin s) (k : ℕ), Y < (k : ℝ) * log (l i) → (k : ℝ) * log (l i) ≤ 3 * Y →
            m i k → (i, k) ∈ F) :
    ∀ᶠ n : ℕ in atTop, 1 / (64 * log 3 * (2 * (max C 1) + 8)) * log n
        * (log (log n) / log (log (log n)))
      ≤ ∑ i, (((Icc 1 n).filter (m i)).card : ℝ) := by
  classical
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have h31 : 1 < log 3 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    exact lt_trans exp_one_lt_d9 (by norm_num)
  set C1 : ℝ := max C 1 with hC1
  have hC11 : 1 ≤ C1 := le_max_right _ _
  have hCC1 : C ≤ C1 := le_max_left _ _
  set C' : ℝ := 2 * C1 + 8 with hC'
  have hC'0 : 0 < C' := by rw [hC']; linarith
  set i0 : Fin s := ⟨0, hs⟩ with hi0
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨i0, mem_univ _⟩
  set a : ℝ := univ.inf' hne fun i => log (l i) with ha
  have ha0 : 0 < a := by
    refine (Finset.lt_inf'_iff _).2 fun i _ => log_pos ?_
    exact_mod_cast (show 1 < l i by have := hl i; omega)
  have hale : ∀ i, a ≤ log (l i) := fun i => inf'_le (fun i => log (l i)) (mem_univ i)
  -- the first window which counts
  obtain ⟨j0, hj0⟩ : ∃ j0 : ℕ, Y1 ≤ (3 : ℝ) ^ j0 := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt Y1 (by norm_num : (1 : ℝ) < 3)
    exact ⟨j, hj.le⟩
  -- at least this many marks up to the height `3 ^ J`
  have hmain : ∀ᶠ J : ℕ in atTop, ∀ n : ℕ, (3 : ℝ) ^ J ≤ a * n →
      (J : ℝ) * log J / (16 * C' * log (log J)) ≤ ∑ i, (((Icc 1 n).filter (m i)).card : ℝ) := by
    have hlogJ : Tendsto (fun J : ℕ => log J) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hsmall : ∀ᶠ t : ℝ in atTop, log t ≤ t / (16 * C') ∧ 1 ≤ log t ∧ 1 ≤ t := by
      have h1 := Real.isLittleO_log_id_atTop.def (show (0 : ℝ) < 1 / (16 * C') by
        exact div_pos one_pos (by linarith))
      filter_upwards [h1, tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop 1]
        with t ht ht1 ht2
      refine ⟨?_, ht1, ht2⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), id_eq,
        abs_of_nonneg (by linarith)] at ht
      refine ht.trans (le_of_eq (by ring))
    filter_upwards [hlogJ.eventually hsmall, eventually_ge_atTop (8 * j0 + 16)] with J hJ hJ0
    intro n hn
    obtain ⟨hlt, hu1, ht1⟩ := hJ
    set t : ℝ := log J with ht
    set u : ℝ := log t with hu
    have hu0 : 0 < u := by linarith
    have ht0 : 0 < t := by linarith
    have hJR : (16 : ℝ) ≤ J := by
      have : 16 ≤ J := by omega
      exact_mod_cast this
    set x : ℝ := t / (4 * C' * u) with hx
    have hx4 : 4 ≤ x := by
      rw [hx, le_div_iff₀ (mul_pos (by linarith) hu0)]
      have h1 := mul_le_mul_of_nonneg_left hlt (show 0 ≤ 16 * C' by linarith)
      have e1 : 16 * C' * (t / (16 * C')) = t := by
        have : (16 : ℝ) * C' ≠ 0 := by linarith
        field_simp
      rw [e1] at h1
      linarith
    have hx0 : 0 ≤ x := by linarith
    set Kx : ℕ := ⌊x⌋₊ with hKx
    have hKx4 : 4 ≤ Kx := Nat.le_floor (by exact_mod_cast hx4)
    set K : ℕ := Kx - 2 with hK
    have hK2 : (K : ℝ) + 2 = (Kx : ℝ) := by
      have : K + 2 = Kx := by omega
      exact_mod_cast this
    have hKxx : (Kx : ℝ) ≤ x := Nat.floor_le hx0
    have hKx1 : (4 : ℝ) ≤ Kx := by exact_mod_cast hKx4
    have hxt : x ≤ t := by
      rw [hx, div_le_iff₀ (mul_pos (by linarith) hu0)]
      have h1 : 1 ≤ 4 * C' * u :=
        one_le_mul_of_one_le_of_one_le (by rw [hC']; linarith) hu1
      exact le_mul_of_one_le_right ht0.le h1
    have hlogK : log ((K : ℝ) + 2) ≤ u := by
      rw [hK2, hu]
      exact log_le_log (by linarith) (hKxx.trans hxt)
    have hlogK0 : 0 ≤ log ((K : ℝ) + 2) := by
      rw [hK2]; exact log_nonneg (by linarith)
    set Lk : ℝ := ((K : ℝ) + 2) * log ((K : ℝ) + 2) with hLk
    have hk2 : (4 : ℝ) ≤ (K : ℝ) + 2 := by rw [hK2]; exact hKx1
    have hlog4 : 1 ≤ log ((K : ℝ) + 2) := by
      rw [le_log_iff_exp_le (by linarith)]
      exact (exp_one_lt_d9.le.trans (by norm_num)).trans hk2
    have hLk4 : (K : ℝ) + 2 ≤ Lk := le_mul_of_one_le_right (by linarith) hlog4
    have hLk1 : 1 ≤ Lk := le_trans (by linarith) hLk4
    obtain ⟨ys, hys, hgood⟩ := h K
    set w : ℝ := max (C * ((K : ℝ) + 2) ^ 3) 1 with hw
    have hw1 : 1 ≤ w := le_max_right _ _
    set low : Finset ℕ := (range J).filter fun j => (3 : ℝ) ^ j < exp (C * ((K : ℝ) + 2) ^ 2)
      with hlow
    set mid : Finset ℕ := ys.biUnion fun y =>
      (range J).filter fun j => y ≤ (3 : ℝ) ^ j ∧ (3 : ℝ) ^ j < w * y with hmid
    set bad : Finset ℕ := range j0 ∪ low ∪ mid with hbad
    -- the number of exceptional windows
    have hlowc : (low.card : ℝ) ≤ C * ((K : ℝ) + 2) ^ 2 + 1 := by
      have hsub : low ⊆ range (⌊C * ((K : ℝ) + 2) ^ 2⌋₊ + 1) := by
        intro j hj
        have h1 := (mem_filter.1 hj).2
        have h2 := log_lt_log (pow_pos (by norm_num) _) h1
        rw [log_pow, log_exp] at h2
        have h4 : (j : ℝ) ≤ C * ((K : ℝ) + 2) ^ 2 :=
          le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h31.le) h2.le
        exact mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor h4))
      have h5 := card_le_card hsub
      rw [card_range] at h5
      have h6 : (low.card : ℝ) ≤ (⌊C * ((K : ℝ) + 2) ^ 2⌋₊ : ℝ) + 1 := by exact_mod_cast h5
      exact h6.trans (add_le_add (Nat.floor_le (mul_nonneg hC.le (sq_nonneg _))) le_rfl)
    have hlogw : log w ≤ (C1 + 3) * ((K : ℝ) + 2) := by
      have h1 : w ≤ C1 * ((K : ℝ) + 2) ^ 3 := by
        refine max_le (mul_le_mul_of_nonneg_right hCC1 (pow_nonneg (by linarith) _)) ?_
        exact one_le_mul_of_one_le_of_one_le hC11 (one_le_pow₀ (by linarith))
      have h2 := log_le_log (lt_of_lt_of_le one_pos hw1) h1
      rw [log_mul (by linarith) (pow_ne_zero _ (by linarith)), log_pow] at h2
      have h4 : log C1 ≤ C1 := log_le_self (by linarith)
      have h5 : log ((K : ℝ) + 2) ≤ (K : ℝ) + 2 := log_le_self (by linarith)
      have h6 : C1 * 1 ≤ C1 * ((K : ℝ) + 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have e1 : (C1 + 3) * ((K : ℝ) + 2) = C1 * ((K : ℝ) + 2) + 3 * ((K : ℝ) + 2) := by ring
      rw [e1]
      push_cast at h2
      linarith
    have hmidc : (mid.card : ℝ) ≤ exp (C * Lk) * ((C1 + 4) * ((K : ℝ) + 2)) := by
      have h0 : mid.card ≤ ∑ y ∈ ys, ((range J).filter fun j =>
          y ≤ (3 : ℝ) ^ j ∧ (3 : ℝ) ^ j < w * y).card := by
        rw [hmid]; exact card_biUnion_le
      have h1 : (mid.card : ℝ) ≤ ∑ y ∈ ys, (((range J).filter fun j =>
          y ≤ (3 : ℝ) ^ j ∧ (3 : ℝ) ^ j < w * y).card : ℝ) := by
        exact_mod_cast h0
      have h2 : ∀ y ∈ ys, (((range J).filter fun j =>
          y ≤ (3 : ℝ) ^ j ∧ (3 : ℝ) ^ j < w * y).card : ℝ) ≤ (C1 + 4) * ((K : ℝ) + 2) := by
        intro y _
        refine (card_pow_between J y w hw1).trans ?_
        have h4 : log w / log 3 ≤ log w := div_le_self (log_nonneg hw1) h31.le
        have e1 : (C1 + 4) * ((K : ℝ) + 2) = (C1 + 3) * ((K : ℝ) + 2) + ((K : ℝ) + 2) := by ring
        rw [e1]
        linarith
      refine h1.trans ((sum_le_sum h2).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith) (by linarith))
      refine hys.trans (le_of_eq ?_)
      rw [hLk, mul_assoc]
    have hexpb : C * ((K : ℝ) + 2) ^ 2 + 1 + exp (C * Lk) * ((C1 + 4) * ((K : ℝ) + 2))
        ≤ exp (C' * Lk) := by
      have hkk : (K : ℝ) + 2 ≤ exp ((K : ℝ) + 2) := le_exp_self _
      have h1 : C * ((K : ℝ) + 2) ^ 2 + 1 ≤ exp ((C1 + 5) * Lk) := by
        have h2 : C * ((K : ℝ) + 2) ^ 2 + 1 ≤ (C1 + 1) * ((K : ℝ) + 2) ^ 2 := by
          have h4 := mul_le_mul_of_nonneg_right hCC1 (sq_nonneg ((K : ℝ) + 2))
          have h5 : (1 : ℝ) ≤ ((K : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
          have e1 : (C1 + 1) * ((K : ℝ) + 2) ^ 2
              = C1 * ((K : ℝ) + 2) ^ 2 + ((K : ℝ) + 2) ^ 2 := by ring
          rw [e1]; linarith
        have h6 : ((K : ℝ) + 2) ^ 2 ≤ exp (2 * ((K : ℝ) + 2)) :=
          (pow_le_exp _ (by linarith) 2).trans_eq (by push_cast; rfl)
        refine h2.trans ((mul_le_mul (le_exp_self _) h6 (sq_nonneg _) (exp_pos _).le).trans ?_)
        rw [← exp_add, exp_le_exp]
        have h7 : (C1 + 1) * 1 ≤ (C1 + 1) * Lk := mul_le_mul_of_nonneg_left hLk1 (by linarith)
        have e2 : (C1 + 5) * Lk = (C1 + 1) * Lk + 4 * Lk := by ring
        rw [e2]; linarith
      have h8 : exp (C * Lk) * ((C1 + 4) * ((K : ℝ) + 2)) ≤ exp ((2 * C1 + 6) * Lk) := by
        have h9 := mul_le_mul (le_exp_self (C1 + 4)) hkk (by linarith) (exp_pos _).le
        have h10 : exp (C * Lk) ≤ exp (C1 * Lk) :=
          exp_le_exp.2 (mul_le_mul_of_nonneg_right hCC1 (by linarith))
        refine (mul_le_mul h10 h9 (mul_nonneg (by linarith) (by linarith)) (exp_pos _).le).trans ?_
        rw [← exp_add, ← exp_add, exp_le_exp]
        have h11 : (C1 + 4) * 1 ≤ (C1 + 4) * Lk := mul_le_mul_of_nonneg_left hLk1 (by linarith)
        have e3 : (2 * C1 + 6) * Lk = C1 * Lk + (C1 + 4) * Lk + 2 * Lk := by ring
        rw [e3]; linarith
      have h12 : exp ((C1 + 5) * Lk) ≤ exp ((2 * C1 + 6) * Lk) :=
        exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      have h13 : 2 ≤ exp Lk := by
        have := add_one_le_exp Lk
        linarith
      have h14 : exp ((2 * C1 + 6) * Lk) * 2 ≤ exp (C' * Lk) := by
        refine (mul_le_mul_of_nonneg_left h13 (exp_pos _).le).trans ?_
        rw [← exp_add, exp_le_exp, hC']
        have e4 : (2 * C1 + 8) * Lk = (2 * C1 + 6) * Lk + Lk + Lk := by ring
        rw [e4]; linarith
      linarith [h1.trans h12]
    have hCLk : C' * Lk ≤ t / 4 := by
      have h1 : Lk ≤ x * u := by
        rw [hLk]
        refine mul_le_mul ?_ hlogK hlogK0 hx0
        rw [hK2]; exact hKxx
      refine (mul_le_mul_of_nonneg_left h1 hC'0.le).trans (le_of_eq ?_)
      have h2 : C' ≠ 0 := hC'0.ne'
      have h4 : u ≠ 0 := hu0.ne'
      rw [hx]
      field_simp
    have hexpJ : exp (t / 4) ≤ (J : ℝ) / 8 := by
      have h0 : (0 : ℝ) < J := by linarith
      have h1 : exp (t / 4) ^ 4 = J := by
        rw [← exp_nat_mul]
        have e1 : ((4 : ℕ) : ℝ) * (t / 4) = t := by push_cast; ring
        rw [e1, ht, exp_log h0]
      have h2 : (J : ℝ) ≤ ((J : ℝ) / 8) ^ 4 := by
        have h4 : (4096 : ℝ) ≤ (J : ℝ) ^ 3 :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hJR 3)
        have h5 := mul_le_mul_of_nonneg_left h4 h0.le
        have e2 : ((J : ℝ) / 8) ^ 4 = (J : ℝ) * (J : ℝ) ^ 3 / 4096 := by ring
        rw [e2, le_div_iff₀ (by norm_num)]
        exact h5
      exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0)
        (div_nonneg h0.le (by norm_num)) (h1.le.trans h2)
    have hbadc : (bad.card : ℝ) ≤ (J : ℝ) / 2 := by
      have h1 : bad.card ≤ j0 + low.card + mid.card := by
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        refine (card_union_le _ _).trans ?_
        rw [card_range]
      have h2 : (bad.card : ℝ) ≤ (j0 : ℝ) + low.card + mid.card := by exact_mod_cast h1
      have h4 : (j0 : ℝ) ≤ (J : ℝ) / 8 := by
        have : 8 * j0 ≤ J := by omega
        have h5 : (8 : ℝ) * j0 ≤ J := by exact_mod_cast this
        linarith
      have h6 : (low.card : ℝ) + mid.card ≤ (J : ℝ) / 8 :=
        (add_le_add hlowc hmidc).trans (hexpb.trans ((exp_le_exp.2 hCLk).trans hexpJ))
      linarith
    -- the windows which are not exceptional
    set good : Finset ℕ := range J \ bad with hgoodset
    have hgoodc : (J : ℝ) / 2 ≤ good.card := by
      have h1 : J ≤ good.card + bad.card := by
        have := Finset.card_le_card_sdiff_add_card (s := range J) (t := bad)
        rwa [card_range] at this
      have h2 : (J : ℝ) ≤ (good.card : ℝ) + bad.card := by exact_mod_cast h1
      linarith
    set W : ℕ → Finset (Fin s × ℕ) := fun j =>
      (univ.sigma fun i => (Icc 1 n).filter (m i)).image (fun x => (x.1, x.2)) |>.filter
        fun x => (3 : ℝ) ^ j < (x.2 : ℝ) * log (l x.1) ∧ (x.2 : ℝ) * log (l x.1) ≤ (3 : ℝ) ^ (j + 1)
      with hW
    set Tm : Finset (Fin s × ℕ) := (univ.sigma fun i => (Icc 1 n).filter (m i)).image
      (fun x => (x.1, x.2)) with hTm
    have hTcard : Tm.card ≤ ∑ i, ((Icc 1 n).filter (m i)).card := by
      refine card_image_le.trans (le_of_eq ?_)
      rw [card_sigma]
    have hWK : ∀ j ∈ good, K + 1 ≤ (W j).card := by
      intro j hj
      obtain ⟨hjJ, hjb⟩ := mem_sdiff.1 hj
      by_contra hlt
      have hle : (W j).card ≤ K := by omega
      have hj0j : j0 ≤ j := by
        by_contra h1
        exact hjb (mem_union_left _ (mem_union_left _ (mem_range.2 (by omega))))
      have hY1 : Y1 ≤ (3 : ℝ) ^ j := hj0.trans (pow_le_pow_right₀ (by norm_num) hj0j)
      have hYlow : exp (C * ((K : ℝ) + 2) ^ 2) ≤ (3 : ℝ) ^ j := by
        by_contra h1
        exact hjb (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hjJ, not_le.1 h1⟩)))
      have hYout : ∀ y ∈ ys, ¬(y ≤ (3 : ℝ) ^ j ∧ (3 : ℝ) ^ j < C * ((K : ℝ) + 2) ^ 3 * y) := by
        intro y hy hcon
        have hy0 : 0 ≤ y := by
          by_contra h1
          have h2 : C * ((K : ℝ) + 2) ^ 3 * y ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hC.le (pow_nonneg (by linarith) _))
              (le_of_lt (not_le.1 h1))
          exact absurd (lt_of_lt_of_le hcon.2 h2) (not_lt.2 (pow_nonneg (by norm_num) _))
        refine hjb (mem_union_right _ (mem_biUnion.2 ⟨y, hy, mem_filter.2 ⟨hjJ, hcon.1, ?_⟩⟩))
        exact lt_of_lt_of_le hcon.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hy0)
      refine hgood _ hY1 hYlow hYout (W j) hle fun i k h1 h2 h4 => ?_
      have h5 : (k : ℝ) * log (l i) ≤ (3 : ℝ) ^ (j + 1) := by
        rw [pow_succ']
        exact h2
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h6 | h6
        · rw [h6, Nat.cast_zero, zero_mul] at h1
          exact absurd h1 (not_lt.2 (pow_nonneg (by norm_num) _))
        · exact h6
      have hkn : k ≤ n := by
        have h7 : (3 : ℝ) ^ (j + 1) ≤ (3 : ℝ) ^ J :=
          pow_le_pow_right₀ (by norm_num) (mem_range.1 hjJ)
        have h8 : (k : ℝ) * a ≤ (n : ℝ) * a := by
          have h9 : (k : ℝ) * a ≤ (k : ℝ) * log (l i) :=
            mul_le_mul_of_nonneg_left (hale i) (Nat.cast_nonneg _)
          have h10 := h9.trans (h5.trans (h7.trans hn))
          rwa [mul_comm a] at h10
        exact_mod_cast le_of_mul_le_mul_right h8 ha0
      exact mem_filter.2 ⟨mem_image.2 ⟨⟨i, k⟩, mem_sigma.2 ⟨mem_univ _,
        mem_filter.2 ⟨mem_Icc.2 ⟨hk1, hkn⟩, h4⟩⟩, rfl⟩, h1, h5⟩
    have hdisj : (↑good : Set ℕ).PairwiseDisjoint W := by
      intro j _ j' _ hne'
      refine disjoint_left.2 fun y hy hy' => ?_
      obtain ⟨_, h1, h2⟩ := mem_filter.1 hy
      obtain ⟨_, h4, h5⟩ := mem_filter.1 hy'
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have : (3 : ℝ) ^ (j + 1) ≤ (3 : ℝ) ^ j' := pow_le_pow_right₀ (by norm_num) hlt
        linarith
      · have : (3 : ℝ) ^ (j' + 1) ≤ (3 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hlt
        linarith
    have hcount : good.card * (K + 1) ≤ ∑ i, ((Icc 1 n).filter (m i)).card := by
      have h1 : ∑ j ∈ good, (W j).card = (good.biUnion W).card := (card_biUnion hdisj).symm
      have h2 : good.biUnion W ⊆ Tm := biUnion_subset.2 fun j _ => filter_subset _ _
      have h4 : good.card * (K + 1) ≤ ∑ j ∈ good, (W j).card := by
        have := sum_le_sum hWK
        rwa [sum_const, smul_eq_mul] at this
      exact h4.trans (h1.le.trans ((card_le_card h2).trans hTcard))
    have hcountR : (good.card : ℝ) * ((K : ℝ) + 1)
        ≤ ∑ i, (((Icc 1 n).filter (m i)).card : ℝ) := by
      exact_mod_cast hcount
    have hK1 : x / 2 ≤ (K : ℝ) + 1 := by
      have h1 : x < (Kx : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : (K : ℝ) + 1 = (Kx : ℝ) - 1 := by linarith
      rw [h2]
      linarith
    refine le_trans ?_ hcountR
    have h1 := mul_le_mul hgoodc hK1 (by linarith : 0 ≤ x / 2) (Nat.cast_nonneg _)
    refine le_trans (le_of_eq ?_) h1
    have h2 : C' ≠ 0 := hC'0.ne'
    have h4 : u ≠ 0 := hu0.ne'
    rw [hx]
    field_simp
    ring
  -- from `J` to `n`
  set Jn : ℕ → ℕ := fun n => ⌊log (a * n) / log 3⌋₊ with hJn
  have hlogn : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglogn : Tendsto (fun n : ℕ => log (log n)) atTop atTop := tendsto_log_atTop.comp hlogn
  have hlogan : ∀ n : ℕ, 1 ≤ n → log (a * n) = log a + log n := fun n hn => by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    exact log_mul ha0.ne' hnR.ne'
  have hJt : Tendsto Jn atTop atTop := by
    refine (tendsto_nat_floor_atTop (α := ℝ)).comp ?_
    refine Tendsto.atTop_div_const h3 ?_
    refine (tendsto_atTop_add_const_left atTop (log a) hlogn).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hlogan n hn).symm
  have hq : 0 < log 3 - 1 := by linarith
  filter_upwards [hJt.eventually hmain, hJt.eventually_ge_atTop 16, eventually_ge_atTop 1,
    hlogn.eventually_ge_atTop (2 * |log a| + 4 * log 3 + |log a| / (log 3 - 1)),
    hloglogn.eventually_ge_atTop (2 * log (2 * log 3) + 2),
    (tendsto_log_atTop.comp hloglogn).eventually_ge_atTop 1] with n hm hJ16 hn1 hL1 hLL hLLL
  set J := Jn n with hJ
  set A : ℝ := log n with hA
  have habs : log a ≤ |log a| := le_abs_self _
  have habs2 : -|log a| ≤ log a := neg_abs_le _
  have habs0 : 0 ≤ |log a| := abs_nonneg _
  have hq0 : 0 ≤ |log a| / (log 3 - 1) := div_nonneg habs0 hq.le
  have hA0 : 0 < A := by linarith
  have hlan : log (a * n) = log a + A := hlogan n hn1
  have hx0 : 0 ≤ log (a * n) / log 3 := by
    rw [hlan]
    exact div_nonneg (by linarith) h3.le
  have hJup : (J : ℝ) ≤ log (a * n) / log 3 := Nat.floor_le hx0
  have hJlt : log (a * n) / log 3 < (J : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have h3J : (3 : ℝ) ^ J ≤ a * n := by
    have h1 : (J : ℝ) * log 3 ≤ log (a * n) := (le_div_iff₀ h3).1 hJup
    have h2 : log ((3 : ℝ) ^ J) ≤ log (a * n) := by rwa [log_pow]
    exact (log_le_log_iff (pow_pos (by norm_num) _) (mul_pos ha0 hnR)).1 h2
  have hJlow : A / (2 * log 3) ≤ (J : ℝ) := by
    have h1 : log (a * n) < ((J : ℝ) + 1) * log 3 := (div_lt_iff₀ h3).1 hJlt
    rw [div_le_iff₀ (by linarith)]
    have e1 : ((J : ℝ) + 1) * log 3 = (J : ℝ) * log 3 + log 3 := by ring
    have e2 : (J : ℝ) * (2 * log 3) = 2 * ((J : ℝ) * log 3) := by ring
    linarith
  have hJA : (J : ℝ) ≤ A := by
    refine hJup.trans ?_
    rw [div_le_iff₀ h3, hlan]
    have h1 : |log a| / (log 3 - 1) ≤ A := by linarith
    have h2 := (div_le_iff₀ hq).1 h1
    have e1 : A * log 3 = A + A * (log 3 - 1) := by ring
    linarith
  have hJ16R : (16 : ℝ) ≤ J := by exact_mod_cast hJ16
  set t : ℝ := log J with ht
  have ht1 : 1 < t := by
    rw [ht, lt_log_iff_exp_lt (by linarith)]
    exact lt_of_lt_of_le (lt_trans exp_one_lt_d9 (by norm_num)) hJ16R
  have htlow : log A / 2 ≤ t := by
    have h1 := log_le_log (div_pos hA0 (by linarith)) hJlow
    rw [log_div hA0.ne' (by linarith : (2 : ℝ) * log 3 ≠ 0)] at h1
    linarith
  have htup : t ≤ log A := log_le_log (by linarith) hJA
  set u : ℝ := log t with hu
  have hu0 : 0 < u := log_pos ht1
  have huup : u ≤ log (log A) := log_le_log (by linarith) htup
  have hLLL' : 1 ≤ log (log A) := hLLL
  have hm' := hm n h3J
  refine le_trans ?_ hm'
  change 1 / (64 * log 3 * C') * A * (log A / log (log A)) ≤ (J : ℝ) * t / (16 * C' * u)
  have h1 : A / (2 * log 3) * (log A / 2) ≤ (J : ℝ) * t := by
    have h2 : 0 ≤ log A := by linarith [hLL, log_nonneg (show (1 : ℝ) ≤ 2 * log 3 by linarith)]
    exact mul_le_mul hJlow htlow (div_nonneg h2 (by norm_num)) (Nat.cast_nonneg _)
  have h4 : (J : ℝ) * t / (16 * C' * log (log A)) ≤ (J : ℝ) * t / (16 * C' * u) :=
    div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      (mul_pos (by linarith) hu0) (mul_le_mul_of_nonneg_left huup (by linarith))
  refine le_trans ?_ h4
  have h5 := div_le_div_of_nonneg_right h1
    (show 0 ≤ 16 * C' * log (log A) from mul_nonneg (by linarith) (by linarith))
  refine le_trans (le_of_eq ?_) h5
  have e1 : log 3 ≠ 0 := h3.ne'
  have e2 : C' ≠ 0 := hC'0.ne'
  have e3 : log (log A) ≠ 0 := by linarith
  field_simp
  ring

/-- A number which is the cut of every base at one height lies in the common grid above it. -/
lemma grid_of_cuts (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs0 : 0 < s) (L : ℕ) (hL : L ≠ 0)
    (c Z : ℝ) (hcZ : c ≤ Z) (α : Fin s → ℕ → ℚ) (hLat : ∀ i n, InLat (L * l i ^ n) (α i n))
    (T : ℚ) (hT : ∀ i, α i ⌊c / log (l i)⌋₊ = T) :
    ∃ z : ℤ, (T : ℝ) = (z : ℝ) / ((L : ℝ) * gAll l Z) := by
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs0⟩, mem_univ _⟩
  have h1 : InLat (L * gAll l c) T :=
    common_inLat hs0 L c fun i => by rw [← hT i]; exact hLat i _
  obtain ⟨z, hz⟩ := h1.mono (mul_dvd_mul_left L (gAll_dvd_mono hl hcZ))
  refine ⟨z, ?_⟩
  have hden : (L : ℝ) * gAll l Z ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hL) (by exact_mod_cast (gcdA_pos hl univ hne Z).ne')
  rw [eq_div_iff hden]
  have := congrArg (fun q : ℚ => (q : ℝ)) hz
  push_cast at this
  exact this

/-- **Corollary 6.26**, digit changes. -/
theorem dc_rate (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hIT : IntervalThm (primes l)) (hg : (univ : Finset (Fin s)).gcd l = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ : ℝ, Irrational ξ → ∀ᶠ n : ℕ in atTop,
      c * log n * (log (log n) / log (log (log n))) ≤ ∑ i, (DC (l i) ξ n : ℝ) := by
  have hs0 : 0 < s := by omega
  obtain ⟨R, hR, habove⟩ : ∃ R : ℝ, R = 3 ∧ Above l R := by
    refine ⟨3, rfl, ?_⟩
    have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs0⟩, mem_univ _⟩
    have hlc0 : 0 ≤ lamAll l := by
      rw [lamAll, dif_pos hne]; exact lam_nonneg l univ hne
    intro k hk f _
    have h1 : ∑ t, lamB l f t ≤ (k : ℝ) := by
      refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun t _ => ?_).trans (le_of_eq ?_)
      · unfold lamB
        split_ifs with h0
        · exact lam_le_one hl _ h0
        · exact zero_le_one
      · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  subst hR
  set P : ℝ := ∑ i, (l i : ℝ) with hP
  have hPb : ∀ i, (l i : ℝ) ≤ P := fun i =>
    single_le_sum (f := fun i => (l i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
  obtain ⟨C, hC, hc⟩ := counted l hl hs hIT (Lc l) (Lc_ne_zero l hl) 3 (by norm_num) habove 2
    (by norm_num) P hPb
  refine ⟨1 / (64 * log 3 * (2 * (max C 1) + 8)), ?_, fun ξ hξ => ?_⟩
  · have h3 : 0 < log 3 := log_pos (by norm_num)
    have : 1 ≤ max C 1 := le_max_right _ _
    exact div_pos one_pos (mul_pos (mul_pos (by norm_num) h3) (by linarith))
  obtain ⟨d, hd0, hd⟩ := irrational_far hξ (Lc_ne_zero l hl)
  have htend : Tendsto (fun Y : ℝ => P * exp (-(2 * Y))) atTop (nhds (P * 0)) :=
    (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (two_pos : (0 : ℝ) < 2))).const_mul P
  rw [mul_zero] at htend
  obtain ⟨Y2, h2⟩ := eventually_atTop.1 (htend.eventually_lt_const hd0)
  refine rate_atTop l hl hs0 (fun i k => digit (l i) ξ k ≠ digit (l i) ξ (k + 1)) C (max Y2 1) hC
    fun K => ?_
  obtain ⟨ys, hys, hmain⟩ := hc K
  refine ⟨ys, hys, fun Y hY1 hYlow hout F hF hall => ?_⟩
  have hY0 : 0 ≤ Y := le_trans zero_le_one (le_trans (le_max_right _ _) hY1)
  obtain ⟨c, _, hcR, T, hT, hz⟩ := hmain Y hYlow hout ξ (fun i => alphaDC (l i) ξ)
    (fun i => approxDC (hl i) ξ)
    (fun i n => inLat_approx l hl i (approxDC (hl i) ξ) n) F hF (by
      intro i j h1 h4 h0
      have hj : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h5 | h5
        · rw [h5, Nat.cast_zero, zero_mul] at h1
          exact absurd h1 (not_lt.2 hY0)
        · exact h5
      refine hall i j h1 h4 fun heq => h0 ?_
      rw [alphaDC_sub (hl i) ξ hj, ← heq, sub_self, Int.cast_zero, zero_div])
  obtain ⟨z, hzT⟩ := grid_of_cuts l hl hs0 (Lc l) (Lc_ne_zero l hl) c (3 * Y) hcR
    (fun i => alphaDC (l i) ξ) (fun i n => inLat_approx l hl i (approxDC (hl i) ξ) n) T hT
  rw [hzT, gAll_eq_one hg, Nat.cast_one, mul_one] at hz
  exact absurd (le_trans (hd z) hz) (not_le.2 (h2 Y (le_trans (le_max_left _ _) hY1)))

/-- **Corollary 6.26**, non-zero digits. -/
theorem nz_rate (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hIT : IntervalThm (primes l)) (hg : (univ : Finset (Fin s)).gcd l = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ : ℝ, Irrational ξ → ∀ᶠ n : ℕ in atTop,
      c * log n * (log (log n) / log (log (log n))) ≤ ∑ i, (NZ (l i) ξ n : ℝ) := by
  have hs0 : 0 < s := by omega
  obtain ⟨R, hR, habove⟩ : ∃ R : ℝ, R = 3 ∧ Above l R := by
    refine ⟨3, rfl, ?_⟩
    have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs0⟩, mem_univ _⟩
    have hlc0 : 0 ≤ lamAll l := by
      rw [lamAll, dif_pos hne]; exact lam_nonneg l univ hne
    intro k hk f _
    have h1 : ∑ t, lamB l f t ≤ (k : ℝ) := by
      refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun t _ => ?_).trans (le_of_eq ?_)
      · unfold lamB
        split_ifs with h0
        · exact lam_le_one hl _ h0
        · exact zero_le_one
      · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  subst hR
  set P : ℝ := ∑ i, (l i : ℝ) with hP
  have hPb : ∀ i, (l i : ℝ) ≤ P := fun i =>
    single_le_sum (f := fun i => (l i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
  obtain ⟨C, hC, hc⟩ := counted l hl hs hIT 1 one_ne_zero 3 (by norm_num) habove 2
    (by norm_num) P hPb
  refine ⟨1 / (64 * log 3 * (2 * (max C 1) + 8)), ?_, fun ξ hξ => ?_⟩
  · have h3 : 0 < log 3 := log_pos (by norm_num)
    have : 1 ≤ max C 1 := le_max_right _ _
    exact div_pos one_pos (mul_pos (mul_pos (by norm_num) h3) (by linarith))
  obtain ⟨d, hd0, hd⟩ := irrational_far hξ one_ne_zero
  have htend : Tendsto (fun Y : ℝ => P * exp (-(2 * Y))) atTop (nhds (P * 0)) :=
    (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (two_pos : (0 : ℝ) < 2))).const_mul P
  rw [mul_zero] at htend
  obtain ⟨Y2, h2⟩ := eventually_atTop.1 (htend.eventually_lt_const hd0)
  refine rate_atTop l hl hs0 (fun i k => digit (l i) ξ k ≠ 0) C (max Y2 1) hC fun K => ?_
  obtain ⟨ys, hys, hmain⟩ := hc K
  refine ⟨ys, hys, fun Y hY1 hYlow hout F hF hall => ?_⟩
  have hY0 : 0 ≤ Y := le_trans zero_le_one (le_trans (le_max_right _ _) hY1)
  have hlat : ∀ (i : Fin s) (n : ℕ), InLat (1 * l i ^ n) (alphaNZ (l i) ξ n) := by
    intro i n
    refine ⟨⌊ξ * (l i : ℝ) ^ n⌋, ?_⟩
    have h0 : ((l i : ℚ)) ^ n ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (show l i ≠ 0 by have := hl i; omega))
    simp only [alphaNZ, one_mul, Nat.cast_pow]
    rw [div_mul_cancel₀ _ h0]
  obtain ⟨c, _, hcR, T, hT, hz⟩ := hmain Y hYlow hout ξ (fun i => alphaNZ (l i) ξ)
    (fun i => approxNZ (hl i) ξ)
    hlat F hF (by
      intro i j h1 h4 h0
      have hj : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h5 | h5
        · rw [h5, Nat.cast_zero, zero_mul] at h1
          exact absurd h1 (not_lt.2 hY0)
        · exact h5
      refine hall i j h1 h4 fun heq => h0 ?_
      rw [alphaNZ_sub (hl i) ξ hj, heq, Int.cast_zero, zero_div])
  obtain ⟨z, hzT⟩ := grid_of_cuts l hl hs0 1 one_ne_zero c (3 * Y) hcR
    (fun i => alphaNZ (l i) ξ) hlat T hT
  rw [hzT, gAll_eq_one hg, Nat.cast_one] at hz
  have h5 := hd z
  rw [Nat.cast_one] at h5
  rw [mul_one] at hz
  exact absurd (le_trans h5 hz) (not_le.2 (h2 Y (le_trans (le_max_left _ _) hY1)))

end TwoPrimesFlag
