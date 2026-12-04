import LeanCheck.TwoPrimesEqualCuts

/-!
# TwoPrimes: numbers which are not very well approximable

If two of the bases are multiplicatively independent (`λ` of all the bases is less than `1`) and
`|ξ - z/q| ≥ c q^(-μ)` for all `q ≥ 1`, then every late window `(Y/(4 max(μ,1)), R Y]` holds more than
`K` digit changes, and more than `K` non-zero digits, of all the bases together
(`tail_changes`, `tail_nonzero`).  So the number of changes, and of non-zero digits, up to the
place `n`, divided by `log n`, tends to infinity (`tail_dc_ratio`, `tail_nz_ratio`).  This is
Theorem 6.19 of the article.

`chain` is the elementary lemma on the expansion of an integer divisible by a high power of a
prime which divides the base (Lemma 6.20).

The subspace theorem is the **hypothesis** `SubspaceThm`.
-/

namespace TwoPrimesFlag

open Finset Real Filter TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

/-- **Lemma 6.20.**  `B` has lower terms `d k p^k`, `k ∈ E`, with small digits and `0 ∈ E`, and a
top term at `p^n`.  If a high power of a prime divisor `r` of `p` divides `B`, then there are
`J + 1` lower terms with `k + 1 ≤ τ^J`. -/
theorem chain {p r v τ n : ℕ} (hp : 2 ≤ p) (hr : r.Prime) (hrp : r ∣ p) (hτ : p ≤ 2 ^ τ)
    (hτ1 : 1 ≤ τ) (E : Finset ℕ) (hE : ∀ k ∈ E, k < n) (d : ℕ → ℤ)
    (hd : ∀ k ∈ E, d k ≠ 0 ∧ |d k| < (p : ℤ)) (h0 : 0 ∈ E) (M B : ℤ)
    (hB : B = ∑ k ∈ E, d k * (p : ℤ) ^ k + M * (p : ℤ) ^ n) (hv : (r : ℤ) ^ v ∣ B)
    (J : ℕ) (hJ : p ^ (τ ^ J) ≤ r ^ v) (hJn : τ ^ J < n) :
    ∃ F ⊆ E, F.card = J + 1 ∧ ∀ k ∈ F, k + 1 ≤ τ ^ J := by
  classical
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (show 0 < p by omega)
  have step : ∀ k ∈ E, p ^ (k + 1) ≤ r ^ v → τ * (k + 1) ≤ n →
      ∃ k' ∈ E, k < k' ∧ k' + 1 ≤ τ * (k + 1) := by
    intro k hk hpk hτn
    set S : ℤ := ∑ u ∈ E.filter (fun u => u ≤ k), d u * (p : ℤ) ^ u with hS
    have hSlt : |S| < (p : ℤ) ^ (k + 1) := by
      have h1 : |S| ≤ ∑ u ∈ range (k + 1), ((p : ℤ) - 1) * (p : ℤ) ^ u := by
        refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun u hu => ?_)
          (sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => ?_))
        · rw [abs_mul, abs_of_nonneg (pow_nonneg hp0.le u)]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp0.le u)
          have := (hd u (mem_filter.1 hu).1).2
          omega
        · exact mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hu).2)
        · exact mul_nonneg (by omega) (pow_nonneg hp0.le u)
      have h2 : ∑ u ∈ range (k + 1), ((p : ℤ) - 1) * (p : ℤ) ^ u = (p : ℤ) ^ (k + 1) - 1 := by
        rw [← mul_sum, mul_geom_sum]
      omega
    have hS0 : S ≠ 0 := by
      intro h
      have h1 : (p : ℤ) ∣ S - d 0 := by
        have h2 : 0 ∈ E.filter (fun u => u ≤ k) := mem_filter.2 ⟨h0, Nat.zero_le _⟩
        rw [hS, ← add_sum_erase _ _ h2, pow_zero, mul_one, add_sub_cancel_left]
        refine dvd_sum fun u hu => ?_
        exact dvd_mul_of_dvd_right (dvd_pow_self _ (mem_erase.1 hu).1) _
      rw [h, zero_sub, dvd_neg] at h1
      have h3 := Int.eq_zero_of_abs_lt_dvd h1 (hd 0 h0).2
      exact (hd 0 h0).1 h3
    have hrS : ¬ (r : ℤ) ^ v ∣ S := by
      intro h
      have h1 : |S| < (r : ℤ) ^ v := lt_of_lt_of_le hSlt (by exact_mod_cast hpk)
      exact hS0 (Int.eq_zero_of_abs_lt_dvd h h1)
    -- the next term, or the top term
    set U : Finset ℕ := insert n (E.filter (fun u => k < u)) with hU
    have hUne : U.Nonempty := insert_nonempty _ _
    set k' := U.min' hUne with hk'
    have hk'mem : k' ∈ U := U.min'_mem hUne
    have hkk' : k < k' := by
      rcases mem_insert.1 hk'mem with h | h
      · rw [h]; exact hE k hk
      · exact (mem_filter.1 h).2
    have hdvd : (p : ℤ) ^ k' ∣ B - S := by
      have hsplit : B - S = ∑ u ∈ E.filter (fun u => ¬ u ≤ k), d u * (p : ℤ) ^ u
          + M * (p : ℤ) ^ n := by
        rw [hB, hS, ← sum_filter_add_sum_filter_not E (fun u => u ≤ k)
          (fun u => d u * (p : ℤ) ^ u)]
        ring
      rw [hsplit]
      refine dvd_add (dvd_sum fun u hu => ?_) ?_
      · obtain ⟨h1, h2⟩ := mem_filter.1 hu
        refine dvd_mul_of_dvd_right (pow_dvd_pow _ ?_) _
        exact U.min'_le u (mem_insert_of_mem (mem_filter.2 ⟨h1, not_le.1 h2⟩))
      · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (U.min'_le n (mem_insert_self _ _))) _
    set a := p.factorization r with ha
    have ha1 : 1 ≤ a := hr.factorization_pos_of_dvd (by omega) hrp
    have hra : (r : ℤ) ^ (a * k') ∣ (p : ℤ) ^ k' := by
      rw [pow_mul]
      refine pow_dvd_pow_of_dvd ?_ _
      exact_mod_cast Nat.ordProj_dvd p r
    have hak : a * k' < v := by
      by_contra h
      have h1 : (r : ℤ) ^ v ∣ B - S := (pow_dvd_pow _ (not_lt.1 h)).trans (hra.trans hdvd)
      have h2 := dvd_sub hv h1
      rw [sub_sub_cancel] at h2
      exact hrS h2
    have hraS : (r : ℤ) ^ (a * k') ∣ S := by
      have h1 : (r : ℤ) ^ (a * k') ∣ B := (pow_dvd_pow _ hak.le).trans hv
      have h2 := dvd_sub h1 (hra.trans hdvd)
      rwa [sub_sub_cancel] at h2
    have hle : (r : ℤ) ^ (a * k') ≤ |S| :=
      Int.le_of_dvd (abs_pos.2 hS0) ((dvd_abs _ _).2 hraS)
    have hk'lt : k' < τ * (k + 1) := by
      have h1 : 2 ^ k' ≤ r ^ (a * k') :=
        le_trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ ha1))
          (Nat.pow_le_pow_left hr.two_le _)
      have h2 : r ^ (a * k') < p ^ (k + 1) := by exact_mod_cast lt_of_le_of_lt hle hSlt
      have h3 : p ^ (k + 1) ≤ 2 ^ (τ * (k + 1)) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left hτ _
      exact (Nat.pow_lt_pow_iff_right one_lt_two).1 (lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3))
    have hk'E : k' ∈ E := by
      rcases mem_insert.1 hk'mem with h | h
      · omega
      · exact (mem_filter.1 h).1
    exact ⟨k', hk'E, hkk', hk'lt⟩
  have hind : ∀ j, j ≤ J → ∃ F ⊆ E, F.card = j + 1 ∧ ∀ k ∈ F, k + 1 ≤ τ ^ j := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨{0}, singleton_subset_iff.2 h0, by simp, fun k hk => ?_⟩
      simp [mem_singleton.1 hk]
    | succ j ih =>
      intro hj
      obtain ⟨F, hFE, hFc, hFb⟩ := ih (by omega)
      have hFne : F.Nonempty := card_pos.1 (by omega)
      set m := F.max' hFne with hm
      have hmF : m ∈ F := F.max'_mem hFne
      have hmb := hFb m hmF
      have h1 : p ^ (m + 1) ≤ r ^ v :=
        le_trans (Nat.pow_le_pow_right (by omega)
          (le_trans hmb (Nat.pow_le_pow_right hτ1 (by omega)))) hJ
      have h2 : τ * (m + 1) ≤ τ ^ (j + 1) := by
        rw [pow_succ']; exact Nat.mul_le_mul_left _ hmb
      have h3 : τ * (m + 1) ≤ n :=
        le_trans h2 (le_trans (Nat.pow_le_pow_right hτ1 hj) hJn.le)
      obtain ⟨k', hk'E, hmk, hk'b⟩ := step m (hFE hmF) h1 h3
      have hk'F : k' ∉ F := fun h => absurd (F.le_max' k' h) (not_le.2 hmk)
      refine ⟨insert k' F, insert_subset hk'E hFE, by rw [card_insert_of_notMem hk'F, hFc],
        fun k hk => ?_⟩
      rcases mem_insert.1 hk with h | h
      · rw [h]; exact le_trans hk'b h2
      · exact le_trans (hFb k h) (Nat.pow_le_pow_right hτ1 (Nat.le_succ _))
  exact hind J le_rfl

variable {s : ℕ}

/-- **Theorem 6.19** for systems of approximations whose steps have small numerators. -/
theorem tail_marks (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (hind : lamAll l < 1) (L : ℕ) (hL : L ≠ 0)
    (ξ μ c : ℝ) (hμ0 : 0 ≤ μ) (hc : 0 < c)
    (hexp : ∀ q : ℕ, 1 ≤ q → ∀ z : ℤ, c * (q : ℝ) ^ (-μ) ≤ |ξ - (z : ℝ) / (q : ℝ)|)
    (R : ℝ) (hR : 1 < R) (habove : Above l R) (K : ℕ)
    (w : Fin s → ℕ) (hw0 : ∀ i, w i ≠ 0) (hwP : ∀ i, w i ≤ l i)
    (α : Fin s → ℕ → ℚ) (hApp : ∀ i, Approx (l i) ξ (α i))
    (hLat : ∀ i n, InLat (L * l i ^ n) (α i n))
    (δ : Fin s → ℕ → ℤ) (hδ : ∀ i j, 1 ≤ j → |δ i j| < (l i : ℤ))
    (hstep : ∀ i j, 1 ≤ j → α i j - α i (j - 1) = (δ i j : ℚ) / ((w i : ℚ) * (l i : ℚ) ^ j))
    (hbase : ∀ i, ∃ M : ℤ, α i 0 = (M : ℚ) / (w i : ℚ)) :
    ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ F : Finset (Fin s × ℕ), F.card ≤ K →
      ¬ ∀ (i : Fin s) (j : ℕ), Y / (4 * max μ 1) < (j : ℝ) * log (l i) →
        (j : ℝ) * log (l i) ≤ R * Y → δ i j ≠ 0 → (i, j) ∈ F := by
  classical
  have hs0 : 0 < s := by omega
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs0⟩, mem_univ _⟩
  set i0 : Fin s := ⟨0, hs0⟩ with hi0
  set Pn : ℕ := ∑ i, l i with hPn
  have hPl : ∀ i, l i ≤ Pn := fun i => single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_univ i)
  set P : ℝ := (Pn : ℝ) with hP
  have hPb : ∀ i, (l i : ℝ) ≤ P := fun i => by rw [hP]; exact_mod_cast hPl i
  have hPn2 : 2 ≤ Pn := le_trans (hl i0) (hPl i0)
  have hP0 : 0 < P := by rw [hP]; exact_mod_cast (show 0 < Pn by omega)
  have hP1 : 1 ≤ P := by rw [hP]; exact_mod_cast (show 1 ≤ Pn by omega)
  set τ : ℕ := Nat.clog 2 Pn + 1 with hτ
  have hτ1 : 1 ≤ τ := Nat.succ_pos _
  have hτP : ∀ i, l i ≤ 2 ^ τ := fun i =>
    le_trans (hPl i) (le_trans (Nat.le_pow_clog one_lt_two Pn)
      (Nat.pow_le_pow_right two_pos (Nat.le_succ _)))
  set ν : ℝ := max μ 1 with hν
  have hν1 : 1 ≤ ν := le_max_right _ _
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν1
  have hlog : ∀ i, 0 < log (l i) := fun i =>
    log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
  -- the number `ε`
  have hlc : lamAll l = lam l univ hne := dif_pos hne
  have hlc0 : 0 ≤ lamAll l := by rw [hlc]; exact lam_nonneg l univ hne
  set ε : ℝ := (1 - lamAll l) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hεlc : (1 + ε) * lamAll l < 1 := by
    have h1 : 0 < (1 - lamAll l) * (2 - lamAll l) := mul_pos (by linarith) (by linarith)
    have e : (1 + ε) * lamAll l = 1 - (1 - lamAll l) * (2 - lamAll l) / 2 := by rw [hε]; ring
    rw [e]; linarith
  set κ : ℝ := ε / (1 + ε) with hκ
  have hκ0 : 0 < κ := div_pos hε0 (by linarith)
  obtain ⟨Y1, h1⟩ := equal_cuts l hl hs hST L hL R hR habove K P hPb
  -- a bound for the places which is needed
  set N0 : ℕ := τ ^ (2 * K + 6) + ⌈((τ ^ (K + 3) : ℕ) + (Pn : ℝ)) / κ⌉₊ + 2 * τ ^ (K + 2) + 1 with hN0
  set Y2 : ℝ := ν * ((N0 : ℝ) * P + log P) + |log (c / P)| with hY2
  set Y3 : ℝ := ν * (4 * (log P + |log (c / P)|)) + 4 * ν * ((τ ^ (K + 2) : ℕ) : ℝ) * P * 2 with hY3
  refine ⟨max (max Y1 Y2) (max Y3 1), fun Y hY F hF hall => ?_⟩
  have hY1 : Y1 ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY
  have hY2' : Y2 ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY
  have hY3' : Y3 ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY
  have hY1' : 1 ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hY
  have hY0 : 0 ≤ Y := le_trans zero_le_one hY1'
  have h4ν : (0 : ℝ) < 4 * ν := by linarith
  have hYsmall : Y / (4 * ν) ≤ Y := div_le_self hY0 (by linarith)
  -- the common value of the cuts
  obtain ⟨c1, hc1l, hc1u, hclose, heq⟩ := h1 Y hY1 ξ α hApp hLat F hF
    (fun i j h2 h3 h4 => by
      have hj : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h5 | h5
        · rw [h5, Nat.cast_zero, zero_mul] at h2
          exact absurd h2 (not_lt.2 hY0)
        · exact h5
      refine hall i j (lt_of_le_of_lt hYsmall h2) h3 fun h6 => h4 ?_
      rw [hstep i j hj, h6, Int.cast_zero, zero_div])
  set N : Fin s → ℕ := fun i => ⌊c1 / log (l i)⌋₊ with hN
  set T : ℚ := α i0 (N i0) with hT
  have hTi : ∀ i, α i (N i) = T := fun i => heq i i0
  -- the last mark of each base before the cut
  set mk : Fin s → Finset ℕ := fun i => (Icc 1 (N i)).filter (fun j => δ i j ≠ 0) with hmk
  set n : Fin s → ℕ := fun i => if h : (mk i).Nonempty then (mk i).max' h else 0 with hn
  have hnN : ∀ i, n i ≤ N i := by
    intro i
    simp only [hn]
    split_ifs with h
    · exact (Finset.mem_Icc.1 (mem_filter.1 ((mk i).max'_mem h)).1).2
    · exact Nat.zero_le _
  have hnmark : ∀ i j, n i < j → j ≤ N i → δ i j = 0 := by
    intro i j hj1 hj2
    by_contra h0
    have hjm : j ∈ mk i := mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hj2⟩, h0⟩
    have h2 : j ≤ n i := by
      simp only [hn]
      rw [dif_pos ⟨j, hjm⟩]
      exact (mk i).le_max' j hjm
    omega
  have hTn : ∀ i, α i (n i) = T := by
    intro i
    rw [← hTi i]
    refine alpha_const (hnN i) fun j hj1 hj2 => ?_
    rw [hstep i j (by omega), hnmark i j hj1 hj2, Int.cast_zero, zero_div]
  have hwQ : ∀ i, (w i : ℚ) ≠ 0 := fun i => by exact_mod_cast hw0 i
  have hlQ : ∀ i, (l i : ℚ) ≠ 0 := fun i => by
    exact_mod_cast (show l i ≠ 0 by have := hl i; omega)
  have hlat : ∀ i m, InLat (w i * l i ^ m) (α i m) := by
    intro i m
    induction m with
    | zero =>
      obtain ⟨M, hM⟩ := hbase i
      refine ⟨M, ?_⟩
      rw [hM, pow_zero, mul_one, div_mul_cancel₀ _ (hwQ i)]
    | succ m ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨z * (l i : ℤ) + δ i (m + 1), ?_⟩
      have h2 := hstep i (m + 1) (Nat.succ_pos _)
      rw [Nat.add_sub_cancel, sub_eq_iff_eq_add] at h2
      have h3 : (w i : ℚ) * (l i : ℚ) ^ (m + 1) ≠ 0 := mul_ne_zero (hwQ i) (pow_ne_zero _ (hlQ i))
      rw [Nat.cast_mul, Nat.cast_pow] at hz ⊢
      rw [h2, add_mul, div_mul_cancel₀ _ h3]
      push_cast
      rw [← hz, pow_succ]
      ring
  -- the denominator of the common value
  set q : ℕ := T.den with hq
  have hq1 : 1 ≤ q := T.den_pos
  have hqdvd : ∀ i, q ∣ w i * l i ^ n i := by
    intro i
    obtain ⟨z, hz⟩ := hlat i (n i)
    rw [hTn i] at hz
    have hd0 : ((w i * l i ^ n i : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast mul_ne_zero (hw0 i) (pow_ne_zero _ (show l i ≠ 0 by have := hl i; omega))
    have h2 : T = Rat.divInt z ((w i * l i ^ n i : ℕ) : ℤ) := by
      rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast hd0)]
      exact_mod_cast hz
    have h3 := Rat.den_dvd z ((w i * l i ^ n i : ℕ) : ℤ)
    rw [← h2] at h3
    exact_mod_cast h3
  have hTR : |ξ - (T : ℝ)| ≤ P * exp (-c1) := by
    have := hclose i0
    rwa [show α i0 ⌊c1 / log (l i0)⌋₊ = T from rfl] at this
  have hlogq : c1 + log (c / P) ≤ ν * log q := by
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
    have h2 := hexp q hq1 T.num
    have e : (T.num : ℝ) / (q : ℝ) = (T : ℝ) := by
      rw [hq]; exact_mod_cast T.num_div_den
    rw [e] at h2
    have h3 := h2.trans hTR
    have h4 := log_le_log (mul_pos hc (rpow_pos_of_pos hqR _)) h3
    rw [log_mul hc.ne' (rpow_pos_of_pos hqR _).ne', log_rpow hqR,
      log_mul hP0.ne' (exp_pos _).ne', log_exp] at h4
    have h5 : 0 ≤ log q := log_natCast_nonneg q
    have h6 : μ * log q ≤ ν * log q := mul_le_mul_of_nonneg_right (le_max_left _ _) h5
    rw [log_div hc.ne' hP0.ne']
    linarith
  set y : Fin s → ℝ := fun i => (n i : ℝ) * log (l i) with hy
  have hylow : ∀ i, log q - log P ≤ y i := by
    intro i
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
    have h2 : q ≤ w i * l i ^ n i := Nat.le_of_dvd
      (Nat.pos_of_ne_zero (mul_ne_zero (hw0 i) (pow_ne_zero _ (show l i ≠ 0 by have := hl i; omega))))
      (hqdvd i)
    have h3 : (q : ℝ) ≤ P * (l i : ℝ) ^ n i := by
      have h4 : (q : ℝ) ≤ (w i : ℝ) * (l i : ℝ) ^ n i := by exact_mod_cast h2
      refine h4.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) _))
      exact le_trans (by exact_mod_cast hwP i) (hPb i)
    have hli : (0 : ℝ) < l i := by exact_mod_cast (show 0 < l i by have := hl i; omega)
    have h5 := log_le_log hqR h3
    rw [log_mul hP0.ne' (pow_ne_zero _ hli.ne'), log_pow] at h5
    simp only [hy]
    linarith
  have hyc : ∀ i, y i ≤ c1 := by
    intro i
    have h2 : (n i : ℝ) ≤ c1 / log (l i) :=
      le_trans (by exact_mod_cast hnN i) (Nat.floor_le (div_nonneg (le_trans hY0 hc1l) (hlog i).le))
    exact (le_div_iff₀ (hlog i)).1 h2
  have hybig : ∀ i, (Y - |log (c / P)|) / ν - log P ≤ y i := by
    intro i
    have h2 : (Y - |log (c / P)|) / ν ≤ log q := by
      rw [div_le_iff₀ hν0, mul_comm]
      have h3 := neg_abs_le (log (c / P))
      linarith
    linarith [hylow i]
  have hlogP : 0 ≤ log P := log_nonneg hP1
  have hlogl : ∀ i, log (l i) ≤ P := fun i => by
    have hli : (0 : ℝ) < l i := by exact_mod_cast (show 0 < l i by have := hl i; omega)
    exact le_trans (le_trans (log_le_sub_one_of_pos hli) (by linarith)) (hPb i)
  have hnbig : ∀ i, N0 ≤ n i := by
    intro i
    have h2 : (N0 : ℝ) * P ≤ y i := by
      refine le_trans ?_ (hybig i)
      rw [le_sub_iff_add_le, le_div_iff₀ hν0]
      have : ν * ((N0 : ℝ) * P + log P) + |log (c / P)| ≤ Y := hY2'
      linarith
    have h3 : y i ≤ (n i : ℝ) * P := mul_le_mul_of_nonneg_left (hlogl i) (Nat.cast_nonneg _)
    have h4 := h2.trans h3
    exact_mod_cast le_of_mul_le_mul_right h4 hP0
  -- a base and a prime
  set m : ℕ → ℝ := fun r => univ.inf' hne fun j => (n j : ℝ) * ((l j).factorization r : ℝ) with hm
  have hm0 : ∀ r, 0 ≤ m r := fun r =>
    le_inf' _ _ fun j _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hex : ∃ i, ∃ r ∈ primes l, (1 + ε) * m r < (n i : ℝ) * ((l i).factorization r : ℝ) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨imax, _, hmax⟩ := exists_max_image univ y hne
    have hmr : ∀ r, m r ≤ y imax * expoF l univ hne r := by
      intro r
      obtain ⟨j, hj, he⟩ := exists_mem_eq_inf' hne fun j => ((l j).factorization r : ℝ) / log (l j)
      have he' : expoF l univ hne r = ((l j).factorization r : ℝ) / log (l j) := he
      have h2 : m r ≤ (n j : ℝ) * ((l j).factorization r : ℝ) :=
        inf'_le (fun j => (n j : ℝ) * ((l j).factorization r : ℝ)) hj
      have h3 : (n j : ℝ) * ((l j).factorization r : ℝ) = y j * expoF l univ hne r := by
        have := (hlog j).ne'
        rw [he']; simp only [hy]; field_simp
      rw [h3] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (hmax j (mem_univ j))
        (expoF_nonneg univ hne r))
    have hsum : ∀ i, y i = ∑ r ∈ primes l, (n i : ℝ) * ((l i).factorization r : ℝ) * log r := by
      intro i
      have hsupp : (l i).factorization.support ⊆ primes l := by
        rw [Nat.support_factorization]
        intro r hr
        rw [Nat.mem_primeFactors] at hr
        exact prime_mem_primes hl hr.1 hr.2.1
      have h2 : log (l i) = ∑ r ∈ primes l, ((l i).factorization r : ℝ) * log r := by
        rw [log_nat_eq_sum_factorization,
          Finsupp.sum_of_support_subset _ hsupp _ (fun r _ => by simp)]
      simp only [hy]
      rw [h2, mul_sum]
      exact sum_congr rfl fun r _ => by ring
    have h2 : y imax ≤ (1 + ε) * (y imax * lamAll l) := by
      calc y imax = ∑ r ∈ primes l, (n imax : ℝ) * ((l imax).factorization r : ℝ) * log r := hsum _
        _ ≤ ∑ r ∈ primes l, (1 + ε) * (y imax * expoF l univ hne r) * log r := by
          refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg r)
          exact (hcon imax r hr).trans (mul_le_mul_of_nonneg_left (hmr r) (by linarith))
        _ = (1 + ε) * (y imax * lamAll l) := by
          rw [hlc, lam, mul_sum, mul_sum]
          exact sum_congr rfl fun r _ => by ring
    have h3 : 0 < y imax := by
      have h4 : (0 : ℝ) < n imax := by
        have : 0 < n imax := lt_of_lt_of_le (by rw [hN0]; omega) (hnbig imax)
        exact_mod_cast this
      exact mul_pos h4 (hlog imax)
    have h4 : y imax * ((1 + ε) * lamAll l) < y imax * 1 := mul_lt_mul_of_pos_left hεlc h3
    have e : (1 + ε) * (y imax * lamAll l) = y imax * ((1 + ε) * lamAll l) := by ring
    linarith
  obtain ⟨i, r, hr, hir⟩ := hex
  have hrp : r.Prime := primes_prime l r hr
  have hli0 : l i ≠ 0 := by have := hl i; omega
  set a := (l i).factorization r with ha
  have ha1 : 1 ≤ a := by
    by_contra h
    have : a = 0 := by omega
    rw [this, Nat.cast_zero, mul_zero] at hir
    exact absurd hir (not_lt.2 (mul_nonneg (by linarith) (hm0 r)))
  have hrl : r ∣ l i := by
    refine (dvd_pow_self r (show a ≠ 0 by omega)).trans ?_
    exact Nat.ordProj_dvd (l i) r
  have hnN0 := hnbig i
  have hnpos : 0 < n i := lt_of_lt_of_le (by rw [hN0]; omega) hnN0
  -- the power of the prime
  set Q : ℕ := w i * l i ^ n i with hQ
  have hQ0 : Q ≠ 0 := mul_ne_zero (hw0 i) (pow_ne_zero _ hli0)
  set V : ℕ := (Q / q).factorization r with hV
  have hQq0 : Q / q ≠ 0 := by
    rw [Nat.div_ne_zero_iff]
    exact ⟨by omega, Nat.le_of_dvd (Nat.pos_of_ne_zero hQ0) (hqdvd i)⟩
  have hqfac : (q.factorization r : ℝ) ≤ m r + Pn := by
    have h2 : ∀ j, q.factorization r ≤ (w j).factorization r + n j * (l j).factorization r := by
      intro j
      have hj0 : w j * l j ^ n j ≠ 0 :=
        mul_ne_zero (hw0 j) (pow_ne_zero _ (show l j ≠ 0 by have := hl j; omega))
      have h3 := (Nat.factorization_le_iff_dvd (by omega) hj0).2 (hqdvd j) r
      rw [Nat.factorization_mul (hw0 j) (pow_ne_zero _ (show l j ≠ 0 by have := hl j; omega)),
        Nat.factorization_pow] at h3
      simpa only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using h3
    have h4 : ∀ j, (w j).factorization r ≤ Pn := fun j =>
      le_trans (Nat.factorization_lt r (hw0 j)).le (le_trans (hwP j) (hPl j))
    obtain ⟨j, _, he⟩ := exists_mem_eq_inf' hne fun j => (n j : ℝ) * ((l j).factorization r : ℝ)
    have he' : m r = (n j : ℝ) * ((l j).factorization r : ℝ) := he
    rw [he']
    have h5 : q.factorization r ≤ n j * (l j).factorization r + Pn := by
      have := h2 j
      have := h4 j
      omega
    exact_mod_cast h5
  have hVlow : κ * (n i : ℝ) - Pn ≤ V := by
    have h2 : (V : ℝ) = ((w i).factorization r : ℝ) + (n i : ℝ) * a - q.factorization r := by
      have h3 := Nat.factorization_div (hqdvd i)
      have h4 := (Nat.factorization_le_iff_dvd (by omega) hQ0).2 (hqdvd i) r
      have h5 : V + q.factorization r = Q.factorization r := by
        have h6 : V = Q.factorization r - q.factorization r := by
          rw [hV, h3, Finsupp.tsub_apply]
        omega
      have h7 : Q.factorization r = (w i).factorization r + n i * a := by
        rw [hQ, Nat.factorization_mul (hw0 i) (pow_ne_zero _ hli0), Nat.factorization_pow]
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, ← ha]
      have h8 : (V : ℝ) + q.factorization r = ((w i).factorization r : ℝ) + (n i : ℝ) * a := by
        exact_mod_cast h5.trans h7
      linarith
    have h3 : κ * ((n i : ℝ) * a) ≤ (n i : ℝ) * a - m r := by
      have h4 : m r ≤ (n i : ℝ) * a / (1 + ε) := by
        rw [le_div_iff₀ (by linarith), mul_comm]; exact hir.le
      have e : (n i : ℝ) * a - (n i : ℝ) * a / (1 + ε) = κ * ((n i : ℝ) * a) := by
        rw [hκ]
        have : (1 : ℝ) + ε ≠ 0 := by linarith
        field_simp
        ring
      linarith
    have h5 : κ * (n i : ℝ) ≤ κ * ((n i : ℝ) * a) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast ha1))
        hκ0.le
    have h6 : (0 : ℝ) ≤ ((w i).factorization r : ℝ) := Nat.cast_nonneg _
    linarith
  have hVbig : τ ^ (K + 3) ≤ V := by
    have h2 : ((τ ^ (K + 3) : ℕ) : ℝ) + Pn ≤ κ * (n i : ℝ) := by
      have h3 : ((((τ ^ (K + 3) : ℕ) : ℝ) + Pn) / κ) ≤ (n i : ℝ) := by
        refine le_trans (Nat.le_ceil _) ?_
        have h4 : ⌈(((τ ^ (K + 3) : ℕ) : ℝ) + (Pn : ℝ)) / κ⌉₊ ≤ n i :=
          le_trans (by rw [hN0]; omega) hnN0
        exact_mod_cast h4
      rw [div_le_iff₀ hκ0, mul_comm] at h3
      exact h3
    have : ((τ ^ (K + 3) : ℕ) : ℝ) ≤ V := by linarith
    exact_mod_cast this
  -- the expansion of the integer `Q T`
  set E : Finset ℕ := (range (n i)).filter (fun k => δ i (n i - k) ≠ 0) with hE
  set d : ℕ → ℤ := fun k => δ i (n i - k) with hd
  have h0E : 0 ∈ E := by
    refine mem_filter.2 ⟨mem_range.2 hnpos, ?_⟩
    rw [Nat.sub_zero]
    have hmne : (mk i).Nonempty := by
      by_contra h
      have : n i = 0 := by simp only [hn]; rw [dif_neg h]
      omega
    have e : n i = (mk i).max' hmne := by simp only [hn]; rw [dif_pos hmne]
    rw [e]
    exact (mem_filter.1 ((mk i).max'_mem hmne)).2
  obtain ⟨M, hM⟩ := hbase i
  set B : ℤ := ∑ k ∈ E, d k * (l i : ℤ) ^ k + M * (l i : ℤ) ^ n i with hB
  have hQT : (B : ℚ) = (Q : ℚ) * T := by
    have hsum : ∀ m, (w i : ℚ) * (l i : ℚ) ^ m * α i m
        = (M : ℚ) * (l i : ℚ) ^ m + ∑ k ∈ range m, (δ i (m - k) : ℚ) * (l i : ℚ) ^ k := by
      intro m
      induction m with
      | zero =>
        rw [pow_zero, mul_one, mul_one, sum_range_zero, add_zero, hM,
          mul_div_cancel₀ _ (hwQ i)]
      | succ m ih =>
        have h2 := hstep i (m + 1) (Nat.succ_pos _)
        rw [Nat.add_sub_cancel, sub_eq_iff_eq_add] at h2
        have h3 : (w i : ℚ) * (l i : ℚ) ^ (m + 1) ≠ 0 :=
          mul_ne_zero (hwQ i) (pow_ne_zero _ (hlQ i))
        have h4 : (w i : ℚ) * (l i : ℚ) ^ (m + 1) * α i (m + 1)
            = (δ i (m + 1) : ℚ) + (l i : ℚ) * ((w i : ℚ) * (l i : ℚ) ^ m * α i m) := by
          rw [h2, mul_add, mul_div_cancel₀ _ h3, pow_succ]
          ring
        rw [h4, ih, sum_range_succ', Nat.sub_zero, pow_zero, mul_one, mul_add, mul_sum]
        have e : ∑ k ∈ range m, (l i : ℚ) * ((δ i (m - k) : ℚ) * (l i : ℚ) ^ k)
            = ∑ k ∈ range m, (δ i (m + 1 - (k + 1)) : ℚ) * (l i : ℚ) ^ (k + 1) := by
          refine sum_congr rfl fun k _ => ?_
          rw [Nat.add_sub_add_right, pow_succ]
          ring
        rw [e, pow_succ]
        ring
    have h5 := hsum (n i)
    rw [hTn i] at h5
    have hE' : ∑ k ∈ E, (d k : ℚ) * (l i : ℚ) ^ k
        = ∑ k ∈ range (n i), (δ i (n i - k) : ℚ) * (l i : ℚ) ^ k := by
      refine sum_filter_of_ne fun k _ h => ?_
      intro h0
      apply h
      have e : d k = 0 := h0
      rw [e, Int.cast_zero, zero_mul]
    rw [hB, hQ]
    push_cast
    rw [hE', h5, add_comm]
  have hBQ : ((Q / q : ℕ) : ℤ) ∣ B := by
    refine ⟨T.num, ?_⟩
    have h2 : (B : ℚ) = (((Q / q : ℕ) : ℤ) : ℚ) * (T.num : ℚ) := by
      rw [hQT, Int.cast_natCast, Nat.cast_div (hqdvd i) (by exact_mod_cast (show q ≠ 0 by omega))]
      have h3 : (T.num : ℚ) = T * (q : ℚ) := by rw [hq]; exact (Rat.mul_den_eq_num T).symm
      have h4 : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      rw [h3]
      field_simp
      rw [hQ]
      ring
    exact_mod_cast h2
  have hrV : (r : ℤ) ^ V ∣ B := by
    refine dvd_trans ?_ hBQ
    exact_mod_cast Nat.ordProj_dvd (Q / q) r
  -- the chain
  have hJ : (l i) ^ (τ ^ (K + 1)) ≤ r ^ V := by
    have h2 : (l i) ^ (τ ^ (K + 1)) ≤ 2 ^ (τ * τ ^ (K + 1)) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (hτP i) _
    have h3 : τ * τ ^ (K + 1) ≤ V := by
      rw [← pow_succ']
      exact le_trans (Nat.pow_le_pow_right hτ1 (by omega)) hVbig
    exact le_trans h2 (le_trans (Nat.pow_le_pow_right two_pos h3)
      (Nat.pow_le_pow_left hrp.two_le _))
  have hJn : τ ^ (K + 1) < n i := by
    have h2 : τ ^ (K + 1) ≤ τ ^ (K + 2) := Nat.pow_le_pow_right hτ1 (by omega)
    have h3 : 2 * τ ^ (K + 2) < n i := lt_of_lt_of_le (by rw [hN0]; omega) hnN0
    have h4 : 0 < τ ^ (K + 2) := Nat.pow_pos hτ1
    omega
  obtain ⟨G, hGE, hGc, hGb⟩ := chain (hl i) hrp hrl (hτP i) hτ1 E
    (fun k hk => mem_range.1 (mem_filter.1 hk).1) d
    (fun k hk => by
      obtain ⟨h2, h3⟩ := mem_filter.1 hk
      have h4 := mem_range.1 h2
      exact ⟨h3, hδ i _ (by omega)⟩)
    h0E M B rfl hrV (K + 1) hJ hJn
  -- these marks lie in the window
  have hmem : ∀ k ∈ G, (i, n i - k) ∈ F := by
    intro k hk
    have hkE := hGE hk
    have hkn : k < n i := mem_range.1 (mem_filter.1 hkE).1
    have hkb := hGb k hk
    have hk2 : k < τ ^ (K + 2) := lt_of_lt_of_le (Nat.lt_of_succ_le hkb)
      (Nat.pow_le_pow_right hτ1 (by omega))
    have hyk : y i - ((τ ^ (K + 2) : ℕ) : ℝ) * P ≤ ((n i - k : ℕ) : ℝ) * log (l i) := by
      rw [Nat.cast_sub hkn.le, sub_mul]
      refine sub_le_sub le_rfl ?_
      exact mul_le_mul (by exact_mod_cast hk2.le) (hlogl i) (hlog i).le (Nat.cast_nonneg _)
    have hlo : Y / (4 * max μ 1) < ((n i - k : ℕ) : ℝ) * log (l i) := by
      rw [← hν]
      refine lt_of_lt_of_le ?_ hyk
      have h2 := hybig i
      have h3 : ν * (4 * (log P + |log (c / P)|)) + 4 * ν * ((τ ^ (K + 2) : ℕ) : ℝ) * P * 2 ≤ Y :=
        hY3'
      have h4 : (0 : ℝ) < ((τ ^ (K + 2) : ℕ) : ℝ) * P :=
        mul_pos (by exact_mod_cast Nat.pow_pos (n := K + 2) hτ1) hP0
      have h5 : Y / (4 * ν) + ((τ ^ (K + 2) : ℕ) : ℝ) * P + |log (c / P)| / ν + log P < Y / ν := by
        rw [lt_div_iff₀ hν0]
        have e : (Y / (4 * ν) + ((τ ^ (K + 2) : ℕ) : ℝ) * P + |log (c / P)| / ν + log P) * ν
            = Y / 4 + ν * (((τ ^ (K + 2) : ℕ) : ℝ) * P) + |log (c / P)| + ν * log P := by
          have := hν0.ne'
          field_simp
        rw [e]
        have h6 : |log (c / P)| ≤ ν * |log (c / P)| := le_mul_of_one_le_left (abs_nonneg _) hν1
        have h7 : 0 ≤ ν * log P := mul_nonneg hν0.le hlogP
        have h8 : 0 < ν * (((τ ^ (K + 2) : ℕ) : ℝ) * P) := mul_pos hν0 h4
        have e2 : ν * (4 * (log P + |log (c / P)|)) + 4 * ν * ((τ ^ (K + 2) : ℕ) : ℝ) * P * 2
            = 4 * (ν * log P) + 4 * (ν * |log (c / P)|)
              + 8 * (ν * (((τ ^ (K + 2) : ℕ) : ℝ) * P)) := by ring
        linarith
      have h9 : (Y - |log (c / P)|) / ν = Y / ν - |log (c / P)| / ν := sub_div _ _ _
      linarith
    have hhi : ((n i - k : ℕ) : ℝ) * log (l i) ≤ R * Y := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (hlog i).le) ((hyc i).trans hc1u)
      exact_mod_cast Nat.sub_le _ _
    exact hall i _ hlo hhi (mem_filter.1 hkE).2
  have hinj : Set.InjOn (fun k => (i, n i - k)) (G : Set ℕ) := by
    intro k1 hk1 k2 hk2 h
    have h3 : n i - k1 = n i - k2 := (Prod.mk.inj h).2
    have h4 := mem_range.1 (mem_filter.1 (hGE hk1)).1
    have h5 := mem_range.1 (mem_filter.1 (hGE hk2)).1
    omega
  have h2 := card_le_card_of_injOn (fun k => (i, n i - k)) hmem hinj
  omega

/-- **Theorem 6.19, digit changes in a window.** -/
theorem tail_changes (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (hind : lamAll l < 1) (ξ μ c : ℝ) (hμ0 : 0 ≤ μ) (hc : 0 < c)
    (hexp : ∀ q : ℕ, 1 ≤ q → ∀ z : ℤ, c * (q : ℝ) ^ (-μ) ≤ |ξ - (z : ℝ) / (q : ℝ)|)
    (R : ℝ) (hR : 1 < R) (habove : Above l R) (K : ℕ) :
    ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ F : Finset (Fin s × ℕ), F.card ≤ K →
      ¬ ∀ (i : Fin s) (k : ℕ), Y / (4 * max μ 1) < (k : ℝ) * log (l i) →
        (k : ℝ) * log (l i) ≤ R * Y → digit (l i) ξ k ≠ digit (l i) ξ (k + 1) → (i, k) ∈ F := by
  have hwb : ∀ i, l i - 1 ≠ 0 := fun i => by have := hl i; omega
  have hcast : ∀ i, ((l i - 1 : ℕ) : ℚ) = (l i : ℚ) - 1 := fun i => by
    rw [Nat.cast_sub (by have := hl i; omega), Nat.cast_one]
  obtain ⟨Y0, h⟩ := tail_marks l hl hs hST hind (Lc l) (Lc_ne_zero l hl) ξ μ c hμ0 hc hexp R hR
    habove K (fun i => l i - 1) hwb (fun i => Nat.sub_le _ _) (fun i => alphaDC (l i) ξ)
    (fun i => approxDC (hl i) ξ) (fun i n => inLat_approx l hl i (approxDC (hl i) ξ) n)
    (fun i j => digit (l i) ξ (j + 1) - digit (l i) ξ j)
    (fun i j hj => by
      have h1 := digit_range (hl i) ξ hj
      have h2 := digit_range (hl i) ξ (show 1 ≤ j + 1 by omega)
      rw [abs_lt]
      exact ⟨by omega, by omega⟩)
    (fun i j hj => by
      rw [alphaDC_sub (hl i) ξ hj]
      congr 1
      rw [hcast i])
    (fun i => by
      refine ⟨⌊ξ * (l i : ℝ) ^ 0⌋ * ((l i : ℤ) - 1) + digit (l i) ξ 1, ?_⟩
      have h0 : (l i : ℚ) - 1 ≠ 0 := by
        have : (2 : ℚ) ≤ l i := by exact_mod_cast hl i
        intro h; linarith
      simp only [alphaDC, pow_zero, div_one, one_mul, zero_add, hcast]
      push_cast
      field_simp)
  refine ⟨Y0, fun Y hY F hF hall => h Y hY F hF fun i j h1 h2 h3 => hall i j h1 h2 fun heq => h3 ?_⟩
  rw [heq, sub_self]

/-- **Theorem 6.19, non-zero digits in a window.** -/
theorem tail_nonzero (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (hind : lamAll l < 1) (ξ μ c : ℝ) (hμ0 : 0 ≤ μ) (hc : 0 < c)
    (hexp : ∀ q : ℕ, 1 ≤ q → ∀ z : ℤ, c * (q : ℝ) ^ (-μ) ≤ |ξ - (z : ℝ) / (q : ℝ)|)
    (R : ℝ) (hR : 1 < R) (habove : Above l R) (K : ℕ) :
    ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ F : Finset (Fin s × ℕ), F.card ≤ K →
      ¬ ∀ (i : Fin s) (k : ℕ), Y / (4 * max μ 1) < (k : ℝ) * log (l i) →
        (k : ℝ) * log (l i) ≤ R * Y → digit (l i) ξ k ≠ 0 → (i, k) ∈ F := by
  have hlat : ∀ (i : Fin s) (n : ℕ), InLat (1 * l i ^ n) (alphaNZ (l i) ξ n) := by
    intro i n
    refine ⟨⌊ξ * (l i : ℝ) ^ n⌋, ?_⟩
    have h0 : ((l i : ℚ)) ^ n ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (show l i ≠ 0 by have := hl i; omega))
    simp only [alphaNZ, one_mul, Nat.cast_pow]
    rw [div_mul_cancel₀ _ h0]
  obtain ⟨Y0, h⟩ := tail_marks l hl hs hST hind 1 one_ne_zero ξ μ c hμ0 hc hexp R hR habove K
    (fun _ => 1) (fun _ => one_ne_zero) (fun i => by have := hl i; omega)
    (fun i => alphaNZ (l i) ξ) (fun i => approxNZ (hl i) ξ) hlat
    (fun i j => digit (l i) ξ j)
    (fun i j hj => by
      have h1 := digit_range (hl i) ξ hj
      rw [abs_lt]
      exact ⟨by omega, by omega⟩)
    (fun i j hj => by rw [alphaNZ_sub (hl i) ξ hj, Nat.cast_one, one_mul])
    (fun i => ⟨⌊ξ * (l i : ℝ) ^ 0⌋, by simp only [alphaNZ, pow_zero, div_one, Nat.cast_one]⟩)
  exact ⟨Y0, h⟩

/-- **Theorem 6.19**: the number of digit changes of all the bases, divided by `log n`, tends to
infinity. -/
theorem tail_dc_ratio (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (hind : lamAll l < 1) (ξ μ c : ℝ) (hμ0 : 0 ≤ μ) (hc : 0 < c)
    (hexp : ∀ q : ℕ, 1 ≤ q → ∀ z : ℤ, c * (q : ℝ) ^ (-μ) ≤ |ξ - (z : ℝ) / (q : ℝ)|) :
    Tendsto (fun n : ℕ => (∑ i, (DC (l i) ξ n : ℝ)) / log n) atTop atTop := by
  obtain ⟨R, hR, habove⟩ := exists_above hl hs
  have h6 : (1 : ℝ) ≤ max μ 1 := le_max_right _ _
  have h4 : (0 : ℝ) < 4 * max μ 1 := by linarith
  have hR' : 1 < 4 * max μ 1 * R := by
    have h1 : (1 : ℝ) ≤ 4 * max μ 1 := by linarith
    exact lt_of_lt_of_le hR (le_mul_of_one_le_left (by linarith) h1)
  refine ratio_atTop l hl (by omega) (fun i k => digit (l i) ξ k ≠ digit (l i) ξ (k + 1)) _ hR'
    fun K => ?_
  obtain ⟨Y0, h⟩ := tail_changes l hl hs hST hind ξ μ c hμ0 hc hexp R hR habove K
  refine ⟨max Y0 0, fun Y hY F hF hall => ?_⟩
  have h5 : Y ≤ 4 * max μ 1 * Y :=
    le_mul_of_one_le_left (le_trans (le_max_right _ _) hY) (by linarith)
  refine h (4 * max μ 1 * Y) (le_trans (le_trans (le_max_left _ _) hY) h5) F hF
    fun i k h1 h2 h3 => hall i k ?_ ?_ h3
  · rwa [mul_div_cancel_left₀ _ h4.ne'] at h1
  · refine h2.trans_eq ?_
    ring

/-- **Theorem 6.19**, non-zero digits. -/
theorem tail_nz_ratio (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (hind : lamAll l < 1) (ξ μ c : ℝ) (hμ0 : 0 ≤ μ) (hc : 0 < c)
    (hexp : ∀ q : ℕ, 1 ≤ q → ∀ z : ℤ, c * (q : ℝ) ^ (-μ) ≤ |ξ - (z : ℝ) / (q : ℝ)|) :
    Tendsto (fun n : ℕ => (∑ i, (NZ (l i) ξ n : ℝ)) / log n) atTop atTop := by
  obtain ⟨R, hR, habove⟩ := exists_above hl hs
  have h6 : (1 : ℝ) ≤ max μ 1 := le_max_right _ _
  have h4 : (0 : ℝ) < 4 * max μ 1 := by linarith
  have hR' : 1 < 4 * max μ 1 * R := by
    have h1 : (1 : ℝ) ≤ 4 * max μ 1 := by linarith
    exact lt_of_lt_of_le hR (le_mul_of_one_le_left (by linarith) h1)
  refine ratio_atTop l hl (by omega) (fun i k => digit (l i) ξ k ≠ 0) _ hR' fun K => ?_
  obtain ⟨Y0, h⟩ := tail_nonzero l hl hs hST hind ξ μ c hμ0 hc hexp R hR habove K
  refine ⟨max Y0 0, fun Y hY F hF hall => ?_⟩
  have h5 : Y ≤ 4 * max μ 1 * Y :=
    le_mul_of_one_le_left (le_trans (le_max_right _ _) hY) (by linarith)
  refine h (4 * max μ 1 * Y) (le_trans (le_trans (le_max_left _ _) hY) h5) F hF
    fun i k h1 h2 h3 => hall i k ?_ ?_ h3
  · rwa [mul_div_cancel_left₀ _ h4.ne'] at h1
  · refine h2.trans_eq ?_
    ring

end TwoPrimesFlag
