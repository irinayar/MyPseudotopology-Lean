import LeanCheck.TwoPrimesTailDigits
import LeanCheck.TwoPrimesNoCommonMany

/-!
# TwoPrimes: a bound of order `log n` for all large `n`

For two multiplicatively independent bases and an irrational `ξ` with
`|ξ - z/h| ≥ exp(-M (log h)^A)` for all large `h`, the numbers of digit changes, and of non-zero
digits, of the two bases among the first `n` places are together at least
`log n / max(A log τ, log R) - C` for every `n ≥ 1` (`all_heights_changes`,
`all_heights_nonzero`).  This is Theorem 6.22 of the article.  **No theorem is assumed.**

`marks_of_common` is the statement that a number which is a cut of all the bases has at least
`log log(denominator) / log τ - C` marks.
-/

namespace TwoPrimesFlag

open Finset Real Filter TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

/-- The lemma on the expansion with a real constant `τ`. -/
theorem chain_real {p r v n : ℕ} (hp : 2 ≤ p) (hr : r.Prime) (hrp : r ∣ p) (τ : ℝ) (hτ1 : 1 ≤ τ)
    (hτ : log p ≤ (τ - 1) * (p.factorization r) * log r)
    (E : Finset ℕ) (hE : ∀ k ∈ E, k < n) (d : ℕ → ℤ)
    (hd : ∀ k ∈ E, d k ≠ 0 ∧ |d k| < (p : ℤ)) (h0 : 0 ∈ E) (M B : ℤ)
    (hB : B = ∑ k ∈ E, d k * (p : ℤ) ^ k + M * (p : ℤ) ^ n) (hv : (r : ℤ) ^ v ∣ B)
    (J : ℕ) (hJ : τ ^ J * log p ≤ v * log r) (hJn : τ ^ J < n) :
    ∃ F ⊆ E, F.card = J + 1 ∧ ∀ k ∈ F, (k : ℝ) + 1 ≤ τ ^ J := by
  classical
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hlp : 0 < log (p : ℝ) := log_pos (by exact_mod_cast (show 1 < p by omega))
  have hlr : 0 < log (r : ℝ) := log_pos (by exact_mod_cast hr.one_lt)
  have step : ∀ k ∈ E, p ^ (k + 1) ≤ r ^ v → τ * ((k : ℝ) + 1) ≤ n →
      ∃ k' ∈ E, k < k' ∧ (k' : ℝ) + 1 ≤ τ * ((k : ℝ) + 1) := by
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
    have haR : (0 : ℝ) < a := by exact_mod_cast ha1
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
    have hk'lt : (k' : ℝ) + 1 ≤ τ * ((k : ℝ) + 1) := by
      have h2 : (r : ℝ) ^ (a * k') < (p : ℝ) ^ (k + 1) := by
        exact_mod_cast lt_of_le_of_lt hle hSlt
      have h3 := log_lt_log (pow_pos hrR _) h2
      rw [log_pow, log_pow] at h3
      push_cast at h3
      have h4 : ((k : ℝ) + 1) * log p ≤ ((k : ℝ) + 1) * ((τ - 1) * a * log r) :=
        mul_le_mul_of_nonneg_left hτ (by positivity)
      have h5 : ((a : ℝ) * log r) * (k' : ℝ) < ((a : ℝ) * log r) * (((k : ℝ) + 1) * (τ - 1)) := by
        have e1 : ((a : ℝ) * log r) * (k' : ℝ) = (a : ℝ) * (k' : ℝ) * log r := by ring
        have e2 : ((a : ℝ) * log r) * (((k : ℝ) + 1) * (τ - 1))
            = ((k : ℝ) + 1) * ((τ - 1) * a * log r) := by ring
        rw [e1, e2]
        exact lt_of_lt_of_le h3 h4
      have h6 := lt_of_mul_lt_mul_left h5 (mul_pos haR hlr).le
      have e3 : τ * ((k : ℝ) + 1) = ((k : ℝ) + 1) * (τ - 1) + ((k : ℝ) + 1) := by ring
      have h7 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      linarith
    have hk'n : k' < n := by
      have : (k' : ℝ) < n := by linarith
      exact_mod_cast this
    have hk'E : k' ∈ E := by
      rcases mem_insert.1 hk'mem with h | h
      · omega
      · exact (mem_filter.1 h).1
    exact ⟨k', hk'E, hkk', hk'lt⟩
  have hind : ∀ j, j ≤ J → ∃ F ⊆ E, F.card = j + 1 ∧ ∀ k ∈ F, (k : ℝ) + 1 ≤ τ ^ j := by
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
      have h1 : p ^ (m + 1) ≤ r ^ v := by
        have h2 : ((m : ℝ) + 1) * log p ≤ v * log r :=
          le_trans (mul_le_mul_of_nonneg_right
            (le_trans hmb (pow_le_pow_right₀ hτ1 (by omega))) hlp.le) hJ
        have h3 : log ((p : ℝ) ^ (m + 1)) ≤ log ((r : ℝ) ^ v) := by
          rw [log_pow, log_pow]; push_cast; exact h2
        have h4 := (log_le_log_iff (pow_pos hpR _) (pow_pos hrR _)).1 h3
        exact_mod_cast h4
      have h2 : τ * ((m : ℝ) + 1) ≤ τ ^ (j + 1) := by
        rw [pow_succ']; exact mul_le_mul_of_nonneg_left hmb (by linarith)
      have h3 : τ * ((m : ℝ) + 1) ≤ n :=
        le_trans h2 (le_trans (pow_le_pow_right₀ hτ1 hj) hJn.le)
      obtain ⟨k', hk'E, hmk, hk'b⟩ := step m (hFE hmF) h1 h3
      have hk'F : k' ∉ F := fun h => absurd (F.le_max' k' h) (not_le.2 hmk)
      refine ⟨insert k' F, insert_subset hk'E hFE, by rw [card_insert_of_notMem hk'F, hFc],
        fun k hk => ?_⟩
      rcases mem_insert.1 hk with h | h
      · rw [h]; exact le_trans hk'b h2
      · exact le_trans (hFb k h) (pow_le_pow_right₀ hτ1 (Nat.le_succ _))
  exact hind J le_rfl

variable {s : ℕ}

/-- A number which is a cut of every base has at least `log log (denominator) / log τ - C` marks. -/
theorem marks_of_common (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 0 < s) (hind : lamAll l < 1)
    (τ : ℝ) (hτ1 : 1 < τ)
    (hτ : ∀ (i : Fin s) (r : ℕ), r.Prime → r ∣ l i →
      log (l i) ≤ (τ - 1) * ((l i).factorization r) * log r)
    (w : Fin s → ℕ) (hw0 : ∀ i, w i ≠ 0) (hwP : ∀ i, w i ≤ l i) :
    ∃ C Q : ℝ, ∀ (α : Fin s → ℕ → ℚ) (δ : Fin s → ℕ → ℤ),
      (∀ i j, 1 ≤ j → |δ i j| < (l i : ℤ)) →
      (∀ i j, 1 ≤ j → α i j - α i (j - 1) = (δ i j : ℚ) / ((w i : ℚ) * (l i : ℚ) ^ j)) →
      (∀ i, ∃ M : ℤ, α i 0 = (M : ℚ) / (w i : ℚ)) →
      ∀ (T : ℚ) (N : Fin s → ℕ), (∀ i, α i (N i) = T) → Q ≤ log T.den →
        ∃ i, ∃ G : Finset ℕ, (∀ j ∈ G, 1 ≤ j ∧ j ≤ N i ∧ δ i j ≠ 0) ∧
          log (log T.den) / log τ - C ≤ (G.card : ℝ) := by
  classical
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, mem_univ _⟩
  set i0 : Fin s := ⟨0, hs⟩ with hi0
  set Pn : ℕ := ∑ i, l i with hPn
  have hPl : ∀ i, l i ≤ Pn := fun i => single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_univ i)
  set P : ℝ := (Pn : ℝ) with hP
  have hPb : ∀ i, (l i : ℝ) ≤ P := fun i => by rw [hP]; exact_mod_cast hPl i
  have hPn2 : 2 ≤ Pn := le_trans (hl i0) (hPl i0)
  have hP0 : 0 < P := by rw [hP]; exact_mod_cast (show 0 < Pn by omega)
  have hP1 : 1 ≤ P := by rw [hP]; exact_mod_cast (show 1 ≤ Pn by omega)
  have hlog : ∀ i, 0 < log (l i) := fun i =>
    log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
  have hlogl : ∀ i, log (l i) ≤ P := fun i => by
    have hli : (0 : ℝ) < l i := by exact_mod_cast (show 0 < l i by have := hl i; omega)
    exact le_trans (le_trans (log_le_sub_one_of_pos hli) (by linarith)) (hPb i)
  have hlogP : 0 ≤ log P := log_nonneg hP1
  have hlτ : 0 < log τ := log_pos hτ1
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
  have hl2 : 0 < log (2 : ℝ) := log_pos one_lt_two
  set κ' : ℝ := min (κ * log 2 / (2 * P)) (1 / 2) with hκ'
  have hκ'0 : 0 < κ' := lt_min (div_pos (mul_pos hκ0 hl2) (by linarith)) (by norm_num)
  set N0 : ℝ := max (max (2 * P / κ) (1 / κ')) 1 with hN0
  have h2P : (0 : ℝ) < 2 * P := by linarith
  refine ⟨(log (2 * P) - log κ') / log τ, max (max (2 * log P) (2 * P * N0)) (log P + 1),
    fun α δ hδ hstep hbase T N hTi hQ => ?_⟩
  have hQ1 : 2 * log P ≤ log T.den := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hQ
  have hQ2 : 2 * P * N0 ≤ log T.den := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQ
  have hQ3 : log P + 1 ≤ log T.den := le_trans (le_max_right _ _) hQ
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
  have hnlow : ∀ i, log q / (2 * P) ≤ (n i : ℝ) := by
    intro i
    have h2 : log q / 2 ≤ (n i : ℝ) * P := by
      have h3 : y i ≤ (n i : ℝ) * P := mul_le_mul_of_nonneg_left (hlogl i) (Nat.cast_nonneg _)
      have h4 := hylow i
      linarith
    rw [div_le_iff₀ h2P]
    have e : (n i : ℝ) * (2 * P) = 2 * ((n i : ℝ) * P) := by ring
    linarith
  have hnbig : ∀ i, N0 ≤ (n i : ℝ) := by
    intro i
    refine le_trans ?_ (hnlow i)
    rw [le_div_iff₀ h2P, mul_comm]
    exact hQ2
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
      have h4 := hylow imax
      linarith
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
  have hnR1 : (1 : ℝ) ≤ n i := le_trans (le_max_right _ _) hnN0
  have hnpos : 0 < n i := by exact_mod_cast lt_of_lt_of_le one_pos hnR1
  set Qn : ℕ := w i * l i ^ n i with hQn
  have hQ0 : Qn ≠ 0 := mul_ne_zero (hw0 i) (pow_ne_zero _ hli0)
  set V : ℕ := (Qn / q).factorization r with hV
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
      have h5 : V + q.factorization r = Qn.factorization r := by
        have h6 : V = Qn.factorization r - q.factorization r := by
          rw [hV, h3, Finsupp.tsub_apply]
        omega
      have h7 : Qn.factorization r = (w i).factorization r + n i * a := by
        rw [hQn, Nat.factorization_mul (hw0 i) (pow_ne_zero _ hli0), Nat.factorization_pow]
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
  -- the expansion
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
  have hQT : (B : ℚ) = (Qn : ℚ) * T := by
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
    rw [hB, hQn]
    push_cast
    rw [hE', h5, add_comm]
  have hBQ : ((Qn / q : ℕ) : ℤ) ∣ B := by
    refine ⟨T.num, ?_⟩
    have h2 : (B : ℚ) = (((Qn / q : ℕ) : ℤ) : ℚ) * (T.num : ℚ) := by
      rw [hQT, Int.cast_natCast, Nat.cast_div (hqdvd i) (by exact_mod_cast (show q ≠ 0 by omega))]
      have h3 : (T.num : ℚ) = T * (q : ℚ) := by rw [hq]; exact (Rat.mul_den_eq_num T).symm
      have h4 : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      rw [h3]
      field_simp
      rw [hQn]
      ring
    exact_mod_cast h2
  have hrV : (r : ℤ) ^ V ∣ B := by
    refine dvd_trans ?_ hBQ
    exact_mod_cast Nat.ordProj_dvd (Qn / q) r
  -- the chain
  have hκn1 : 1 ≤ κ' * n i := by
    have h2 : 1 / κ' ≤ (n i : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnN0
    rw [div_le_iff₀ hκ'0, mul_comm] at h2
    exact h2
  have hVhalf : κ * (n i : ℝ) / 2 ≤ V := by
    have h2 : 2 * P / κ ≤ (n i : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnN0
    rw [div_le_iff₀ hκ0, mul_comm (n i : ℝ)] at h2
    have h3 : κ * (n i : ℝ) - P ≤ V := hVlow
    linarith
  set J : ℕ := ⌊log (κ' * n i) / log τ⌋₊ with hJdef
  have hx0 : 0 ≤ log (κ' * n i) / log τ := div_nonneg (log_nonneg hκn1) hlτ.le
  have hτJ : τ ^ J ≤ κ' * n i := by
    have h2 : (J : ℝ) ≤ log (κ' * n i) / log τ := Nat.floor_le hx0
    rw [le_div_iff₀ hlτ] at h2
    have h3 : log (τ ^ J) ≤ log (κ' * n i) := by rw [log_pow]; exact h2
    exact (log_le_log_iff (pow_pos (lt_trans one_pos hτ1) _) (lt_of_lt_of_le one_pos hκn1)).1 h3
  have hJv : τ ^ J * log (l i) ≤ V * log r := by
    have h2 : κ' ≤ κ * log 2 / (2 * P) := min_le_left _ _
    have h3 : κ' * n i * log (l i) ≤ κ * (n i : ℝ) / 2 * log 2 := by
      have h4 : κ' * n i * log (l i) ≤ κ * log 2 / (2 * P) * n i * P :=
        mul_le_mul (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)) (hlogl i) (hlog i).le
          (mul_nonneg (div_nonneg (mul_nonneg hκ0.le hl2.le) h2P.le) (Nat.cast_nonneg _))
      have e : κ * log 2 / (2 * P) * n i * P = κ * (n i : ℝ) / 2 * log 2 := by
        have := hP0.ne'
        field_simp
      linarith
    have h5 : log (2 : ℝ) ≤ log r := log_le_log two_pos (by exact_mod_cast hrp.two_le)
    exact le_trans (mul_le_mul_of_nonneg_right hτJ (hlog i).le)
      (le_trans h3 (mul_le_mul hVhalf h5 hl2.le (Nat.cast_nonneg _)))
  have hJn : τ ^ J < n i := by
    have h2 : κ' * n i ≤ 1 / 2 * n i :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
    linarith
  obtain ⟨G, hGE, hGc, _⟩ := chain_real (hl i) hrp hrl τ hτ1.le (hτ i r hrp hrl) E
    (fun k hk => mem_range.1 (mem_filter.1 hk).1) d
    (fun k hk => by
      obtain ⟨h2, h3⟩ := mem_filter.1 hk
      have h4 := mem_range.1 h2
      exact ⟨h3, hδ i _ (by omega)⟩)
    h0E M B rfl hrV J hJv hJn
  have hinj : Set.InjOn (fun k => n i - k) (G : Set ℕ) := by
    intro k1 hk1 k2 hk2 h
    have h3 : n i - k1 = n i - k2 := h
    have h4 := mem_range.1 (mem_filter.1 (hGE hk1)).1
    have h5 := mem_range.1 (mem_filter.1 (hGE hk2)).1
    omega
  refine ⟨i, G.image (fun k => n i - k), fun j hj => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 hj
    obtain ⟨h2, h3⟩ := mem_filter.1 (hGE hk)
    have h4 := mem_range.1 h2
    have h5 := hnN i
    exact ⟨by omega, by omega, h3⟩
  · rw [card_image_of_injOn hinj, hGc]
    have h2 : log (κ' * n i) / log τ < (J : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : log (log q) - log (2 * P) ≤ log (n i) := by
      have hlq : 0 < log (q : ℝ) := by linarith
      have h4 := log_le_log (div_pos hlq h2P) (hnlow i)
      rwa [log_div hlq.ne' h2P.ne'] at h4
    have h5 : log (κ' * n i) = log κ' + log (n i) :=
      log_mul hκ'0.ne' (by positivity)
    have h6 : log (log q) / log τ - (log (2 * P) - log κ') / log τ ≤ log (κ' * n i) / log τ := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hlτ.le
    push_cast
    linarith

/-- With two multiplicatively independent bases, above the ratio `2 - λ` an empty window makes the
two cuts at its beginning equal. -/
theorem empty_equal (l : Fin 2 → ℕ) (hl : ∀ t, 2 ≤ l t) (L : ℕ) (hL : L ≠ 0) (R : ℝ) (hR1 : 1 < R)
    (hR : 2 - lamAll l < R) :
    ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ ξ : ℝ, ∀ α : Fin 2 → ℕ → ℚ,
      (∀ i, Approx (l i) ξ (α i)) → (∀ i n, InLat (L * l i ^ n) (α i n)) →
      (∀ (i : Fin 2) (j : ℕ), Y < (j : ℝ) * log (l i) → (j : ℝ) * log (l i) ≤ R * Y →
        α i j - α i (j - 1) = 0) →
      (∀ i, α i ⌊Y / log (l i)⌋₊ = α 0 ⌊Y / log (l 0)⌋₊) ∧
        |ξ - (α 0 ⌊Y / log (l 0)⌋₊ : ℝ)| ≤ (l 0 : ℝ) * exp (-(R * Y)) := by
  classical
  have hne : (univ : Finset (Fin 2)).Nonempty := univ_nonempty
  obtain ⟨C, hC⟩ := log_gcdA hl (univ : Finset (Fin 2)) hne
  have hlc : lamAll l = lam l univ hne := dif_pos hne
  have hlog : ∀ i, 0 < log (l i) := fun i =>
    log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
  have hLR : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  set S : ℝ := (l 0 : ℝ) + l 1 with hS
  have hS0 : 0 < S := by
    have h0 : (2 : ℝ) ≤ l 0 := by exact_mod_cast hl 0
    have h1 : (2 : ℝ) ≤ l 1 := by exact_mod_cast hl 1
    rw [hS]; linarith
  set g : ℝ := R - (2 - lamAll l) with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  refine ⟨max 0 ((log (L * S) + C + 1) / g), fun Y hY ξ α hApp hLat hempty => ?_⟩
  have hY0 : 0 ≤ Y := le_trans (le_max_left _ _) hY
  have hYg : log (L * S) + C + 1 ≤ g * Y := by
    have h := (div_le_iff₀ hg0).1 (le_trans (le_max_right _ _) hY)
    rwa [mul_comm Y g] at h
  have hR0 : 0 ≤ R * Y := mul_nonneg (by linarith) hY0
  set n : Fin 2 → ℕ := fun i => ⌊Y / log (l i)⌋₊ with hn
  have hclose : ∀ i, |ξ - (α i (n i) : ℝ)| ≤ (l i : ℝ) * exp (-(R * Y)) := by
    intro i
    have hnM : n i ≤ ⌊R * Y / log (l i)⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right (le_mul_of_one_le_left hY0 hR1.le) (hlog i).le)
    have hconst : α i (n i) = α i ⌊R * Y / log (l i)⌋₊ := by
      refine alpha_const hnM fun j hj1 hj2 => hempty i j ?_ ?_
      · have h1 : Y / log (l i) < (j : ℝ) := (Nat.floor_lt (div_nonneg hY0 (hlog i).le)).1 hj1
        exact (div_lt_iff₀ (hlog i)).1 h1
      · have h1 : (j : ℝ) ≤ R * Y / log (l i) :=
          le_trans (by exact_mod_cast hj2) (Nat.floor_le (div_nonneg hR0 (hlog i).le))
        exact (le_div_iff₀ (hlog i)).1 h1
    rw [hconst]
    exact ((hApp i).close _).trans (pow_floor_bound (hl i) hR0)
  have heq : α 0 (n 0) = α 1 (n 1) := by
    by_contra hneq
    set a : ℕ := l 0 ^ n 0 with ha
    set b : ℕ := l 1 ^ n 1 with hb
    have ha0 : 0 < a := pow_pos (by have := hl 0; omega) _
    have hb0 : 0 < b := pow_pos (by have := hl 1; omega) _
    have hlcm0 : 0 < Nat.lcm a b := Nat.lcm_pos ha0 hb0
    have hlat : InLat (L * Nat.lcm a b) (α 0 (n 0) - α 1 (n 1)) :=
      InLat.sub ((hLat 0 (n 0)).mono (mul_dvd_mul_left _ (Nat.dvd_lcm_left a b)))
        ((hLat 1 (n 1)).mono (mul_dvd_mul_left _ (Nat.dvd_lcm_right a b)))
    obtain ⟨z, hz⟩ := hlat
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, Int.cast_zero, mul_eq_zero] at hz
      rcases hz with h1 | h1
      · exact hneq (sub_eq_zero.1 h1)
      · have : L * Nat.lcm a b ≠ 0 := mul_ne_zero hL hlcm0.ne'
        exact this (by exact_mod_cast h1)
    have h1 : (1 : ℝ) ≤ |(α 0 (n 0) : ℝ) - (α 1 (n 1) : ℝ)| * ((L : ℝ) * Nat.lcm a b) := by
      have h2 : ((α 0 (n 0) : ℝ) - (α 1 (n 1) : ℝ)) * ((L : ℝ) * Nat.lcm a b) = (z : ℝ) := by
        have h3 : (((α 0 (n 0) - α 1 (n 1)) * ((L * Nat.lcm a b : ℕ) : ℚ) : ℚ) : ℝ)
            = ((z : ℚ) : ℝ) := by rw [hz]
        push_cast at h3 ⊢
        exact h3
      have h4 : |((α 0 (n 0) : ℝ) - (α 1 (n 1) : ℝ)) * ((L : ℝ) * Nat.lcm a b)| = |(z : ℝ)| := by
        rw [h2]
      rw [abs_mul, abs_of_nonneg (mul_nonneg hLR.le (Nat.cast_nonneg _))] at h4
      rw [h4]
      exact_mod_cast Int.one_le_abs hz0
    have h5 : |(α 0 (n 0) : ℝ) - (α 1 (n 1) : ℝ)| ≤ S * exp (-(R * Y)) := by
      have h6 := abs_sub_le (α 0 (n 0) : ℝ) ξ (α 1 (n 1) : ℝ)
      rw [abs_sub_comm (α 0 (n 0) : ℝ) ξ] at h6
      have e : S * exp (-(R * Y)) = (l 0 : ℝ) * exp (-(R * Y)) + (l 1 : ℝ) * exp (-(R * Y)) := by
        rw [hS]; ring
      have := hclose 0
      have := hclose 1
      linarith
    have hgA : gAll l Y ∣ Nat.gcd a b :=
      Nat.dvd_gcd (gcdA_dvd l univ Y (mem_univ 0)) (gcdA_dvd l univ Y (mem_univ 1))
    have hgcd : exp (lamAll l * Y - C) ≤ (Nat.gcd a b : ℝ) := by
      have hgpos : (0 : ℝ) < gAll l Y := by exact_mod_cast gcdA_pos hl univ hne Y
      have h6 := (hC Y hY0).1
      rw [← hlc] at h6
      have h7 : exp (lamAll l * Y - C) ≤ (gAll l Y : ℝ) := by
        rw [← exp_log hgpos]
        exact exp_le_exp.2 h6
      refine h7.trans ?_
      exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b ha0) hgA
    have hpow : ∀ i, ((l i : ℝ)) ^ n i ≤ exp Y := by
      intro i
      have hli : (0 : ℝ) < l i := by exact_mod_cast (show 0 < l i by have := hl i; omega)
      rw [← exp_log (pow_pos hli (n i)), log_pow]
      refine exp_le_exp.2 ?_
      have h6 : (n i : ℝ) ≤ Y / log (l i) := Nat.floor_le (div_nonneg hY0 (hlog i).le)
      exact (le_div_iff₀ (hlog i)).1 h6
    have hlcm : (Nat.lcm a b : ℝ) ≤ exp ((2 - lamAll l) * Y + C) := by
      have h6 : (Nat.gcd a b : ℝ) * Nat.lcm a b = (a : ℝ) * b := by
        exact_mod_cast Nat.gcd_mul_lcm a b
      have h7 : (a : ℝ) * b ≤ exp Y * exp Y := by
        have ea : (a : ℝ) = (l 0 : ℝ) ^ n 0 := by rw [ha, Nat.cast_pow]
        have eb : (b : ℝ) = (l 1 : ℝ) ^ n 1 := by rw [hb, Nat.cast_pow]
        rw [ea, eb]
        exact mul_le_mul (hpow 0) (hpow 1) (pow_nonneg (Nat.cast_nonneg _) _) (exp_pos _).le
      have h8 : exp (lamAll l * Y - C) * Nat.lcm a b ≤ exp Y * exp Y :=
        le_trans (mul_le_mul_of_nonneg_right hgcd (Nat.cast_nonneg _)) (h6.le.trans h7)
      have h9 : exp Y * exp Y = exp (lamAll l * Y - C) * exp ((2 - lamAll l) * Y + C) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      rw [h9] at h8
      exact le_of_mul_le_mul_left h8 (exp_pos _)
    have h10 : (1 : ℝ) ≤ S * exp (-(R * Y)) * ((L : ℝ) * exp ((2 - lamAll l) * Y + C)) :=
      h1.trans (mul_le_mul h5 (mul_le_mul_of_nonneg_left hlcm hLR.le)
        (mul_nonneg hLR.le (Nat.cast_nonneg _)) (mul_nonneg hS0.le (exp_pos _).le))
    have h11 : S * exp (-(R * Y)) * ((L : ℝ) * exp ((2 - lamAll l) * Y + C))
        = exp (log (L * S) + C - g * Y) := by
      have h12 : exp (log (L * S) + C - g * Y)
          = (L * S) * (exp (-(R * Y)) * exp ((2 - lamAll l) * Y + C)) := by
        rw [← exp_add]
        have e : log (L * S) + C - g * Y
            = log (L * S) + (-(R * Y) + ((2 - lamAll l) * Y + C)) := by rw [hg]; ring
        rw [e, exp_add, exp_log (mul_pos hLR hS0)]
      rw [h12]; ring
    rw [h11] at h10
    have h13 : exp (log (L * S) + C - g * Y) < 1 := by
      rw [exp_lt_one_iff]; linarith
    linarith
  refine ⟨fun i => ?_, hclose 0⟩
  show α i (n i) = α 0 (n 0)
  fin_cases i
  · rfl
  · exact heq.symm

/-- **Theorem 6.22** for systems of approximations whose steps have small numerators. -/
theorem all_heights_marks (l : Fin 2 → ℕ) (hl : ∀ t, 2 ≤ l t) (hind : lamAll l < 1)
    (R : ℝ) (hR : 2 - lamAll l < R) (τ : ℝ) (hτ1 : 1 < τ)
    (hτ : ∀ (i : Fin 2) (r : ℕ), r.Prime → r ∣ l i →
      log (l i) ≤ (τ - 1) * ((l i).factorization r) * log r)
    (ξ : ℝ) (hξ : Irrational ξ) (A M : ℝ) (hA : 1 ≤ A) (hM : 0 < M) (h0 : ℕ)
    (happ : ∀ h : ℕ, h0 ≤ h → ∀ z : ℤ, exp (-(M * (log h) ^ A)) ≤ |ξ - (z : ℝ) / (h : ℝ)|)
    (L : ℕ) (hL : L ≠ 0) (w : Fin 2 → ℕ) (hw0 : ∀ i, w i ≠ 0) (hwP : ∀ i, w i ≤ l i)
    (α : Fin 2 → ℕ → ℚ) (hApp : ∀ i, Approx (l i) ξ (α i))
    (hLat : ∀ i n, InLat (L * l i ^ n) (α i n))
    (δ : Fin 2 → ℕ → ℤ) (hδ : ∀ i j, 1 ≤ j → |δ i j| < (l i : ℤ))
    (hstep : ∀ i j, 1 ≤ j → α i j - α i (j - 1) = (δ i j : ℚ) / ((w i : ℚ) * (l i : ℚ) ^ j))
    (hbase : ∀ i, ∃ M : ℤ, α i 0 = (M : ℚ) / (w i : ℚ)) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → log n / max (A * log τ) (log R) - C ≤
      ∑ i, (((Icc 1 n).filter (fun k => δ i k ≠ 0)).card : ℝ) := by
  classical
  have hlc1 : lamAll l ≤ 1 := hind.le
  have hR1 : 1 < R := by linarith
  have hR0 : 0 < R := by linarith
  have hlR : 0 < log R := log_pos hR1
  have hlτ : 0 < log τ := log_pos hτ1
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hA
  have hAτ : 0 < A * log τ := mul_pos hA0 hlτ
  set D : ℝ := max (A * log τ) (log R) with hD
  have hD0 : 0 < D := lt_of_lt_of_le hlR (le_max_right _ _)
  have hlog : ∀ i, 0 < log (l i) := fun i =>
    log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
  obtain ⟨C1, Q1, hmc⟩ := marks_of_common l hl two_pos hind τ hτ1 hτ w hw0 hwP
  obtain ⟨Ye, hee⟩ := empty_equal l hl L hL R hR1 hR
  have hl00 : (0 : ℝ) < l 0 := by exact_mod_cast (show 0 < l 0 by have := hl 0; omega)
  -- numbers with a small denominator are not close to `ξ`
  set Qb : ℕ := max h0 ⌈exp (max Q1 1)⌉₊ with hQb
  obtain ⟨ε0, hε0, hfar⟩ := irrational_far hξ (Nat.factorial_ne_zero Qb)
  have hfar' : ∀ T : ℚ, T.den ≤ Qb → ε0 ≤ |ξ - (T : ℝ)| := by
    intro T hT
    obtain ⟨c, hc⟩ := Nat.dvd_factorial T.den_pos hT
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, mul_zero] at hc
      exact Nat.factorial_ne_zero _ hc
    have h1 := hfar (T.num * (c : ℤ))
    have e : ((T.num * (c : ℤ) : ℤ) : ℝ) / (Nat.factorial Qb : ℝ) = (T : ℝ) := by
      rw [hc]
      push_cast
      rw [mul_div_mul_right _ _ (by exact_mod_cast hc0)]
      exact_mod_cast T.num_div_den
    rwa [e] at h1
  have htend : Tendsto (fun Y : ℝ => (l 0 : ℝ) * exp (-Y)) atTop (nhds ((l 0 : ℝ) * 0)) :=
    tendsto_exp_neg_atTop_nhds_zero.const_mul _
  rw [mul_zero] at htend
  obtain ⟨Ys, hsmall⟩ := eventually_atTop.1 (htend.eventually_lt_const hε0)
  -- the marks below the height of an empty window
  set Y1 : ℝ := max (max (max Ye Ys) (max (log (l 0) / (R - 1)) (M * (max Q1 1) ^ A))) 1 with hY1
  have key : ∀ Y : ℝ, Y1 ≤ Y →
      (∀ (i : Fin 2) (j : ℕ), Y < (j : ℝ) * log (l i) → (j : ℝ) * log (l i) ≤ R * Y →
        δ i j = 0) →
      log Y / (A * log τ) - (C1 + log M / (A * log τ)) ≤
        ∑ i, (((Icc 1 ⌊Y / log (l i)⌋₊).filter (fun k => δ i k ≠ 0)).card : ℝ) := by
    intro Y hY hempty
    have hYe : Ye ≤ Y := le_trans (le_trans (le_trans (le_trans (le_max_left _ _)
      (le_max_left _ _)) (le_max_left _ _)) (le_refl _)) hY
    have hYs : Ys ≤ Y := le_trans (le_trans (le_trans (le_trans (le_max_right _ _)
      (le_max_left _ _)) (le_max_left _ _)) (le_refl _)) hY
    have hYl : log (l 0) / (R - 1) ≤ Y := le_trans (le_trans (le_trans (le_trans (le_max_left _ _)
      (le_max_right _ _)) (le_max_left _ _)) (le_refl _)) hY
    have hYM : M * (max Q1 1) ^ A ≤ Y := le_trans (le_trans (le_trans (le_trans (le_max_right _ _)
      (le_max_right _ _)) (le_max_left _ _)) (le_refl _)) hY
    have hY1' : 1 ≤ Y := le_trans (le_max_right _ _) hY
    have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1'
    obtain ⟨heq, hclose⟩ := hee Y hYe ξ α hApp hLat (fun i j h1 h2 => by
      have hj : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h5 | h5
        · rw [h5, Nat.cast_zero, zero_mul] at h1
          exact absurd h1 (not_lt.2 hY0.le)
        · exact h5
      rw [hstep i j hj, hempty i j h1 h2, Int.cast_zero, zero_div])
    set T : ℚ := α 0 ⌊Y / log (l 0)⌋₊ with hT
    have hYR : Y ≤ R * Y := le_mul_of_one_le_left hY0.le hR1.le
    have hden : Qb < T.den := by
      by_contra h
      have h1 := hfar' T (not_lt.1 h)
      have h2 : (l 0 : ℝ) * exp (-(R * Y)) ≤ (l 0 : ℝ) * exp (-Y) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hl00.le
      have h3 := hsmall Y hYs
      linarith
    have hh0 : h0 ≤ T.den := le_trans (le_max_left _ _) hden.le
    have hlden : (Y / M) ^ (1 / A) ≤ log T.den := by
      have h1 := happ T.den hh0 T.num
      have e : (T.num : ℝ) / (T.den : ℝ) = (T : ℝ) := by exact_mod_cast T.num_div_den
      rw [e] at h1
      have h2 := h1.trans hclose
      have h3 := log_le_log (exp_pos _) h2
      rw [log_exp, log_mul hl00.ne' (exp_pos _).ne', log_exp] at h3
      have h4 : log (l 0) ≤ (R - 1) * Y := by
        rw [div_le_iff₀ (by linarith), mul_comm] at hYl
        exact hYl
      have h5 : Y / M ≤ (log T.den) ^ A := by
        rw [div_le_iff₀ hM, mul_comm]
        have e2 : (R - 1) * Y = R * Y - Y := by ring
        linarith
      have h6 := rpow_le_rpow (div_nonneg hY0.le hM.le) h5 (show 0 ≤ 1 / A by positivity)
      rwa [← rpow_mul (log_natCast_nonneg _), mul_one_div, div_self hA0.ne', rpow_one] at h6
    have hQ1 : Q1 ≤ log T.den := by
      refine le_trans (le_trans (le_max_left Q1 1) ?_) hlden
      have h1 : (max Q1 1) ^ A ≤ Y / M := by
        rw [le_div_iff₀ hM, mul_comm]; exact hYM
      have h2 := rpow_le_rpow (rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) A) h1
        (show 0 ≤ 1 / A by positivity)
      rwa [← rpow_mul (le_trans zero_le_one (le_max_right _ _)), mul_one_div, div_self hA0.ne',
        rpow_one] at h2
    obtain ⟨i, G, hG, hGc⟩ := hmc α δ hδ hstep hbase T (fun i => ⌊Y / log (l i)⌋₊)
      (fun i => heq i) hQ1
    have hsub : G ⊆ (Icc 1 ⌊Y / log (l i)⌋₊).filter (fun k => δ i k ≠ 0) := fun j hj => by
      obtain ⟨h1, h2, h3⟩ := hG j hj
      exact mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, h3⟩
    have hcard : (G.card : ℝ) ≤
        ∑ i, (((Icc 1 ⌊Y / log (l i)⌋₊).filter (fun k => δ i k ≠ 0)).card : ℝ) := by
      refine le_trans (Nat.cast_le.2 (card_le_card hsub)) ?_
      exact single_le_sum (f := fun i => (((Icc 1 ⌊Y / log (l i)⌋₊).filter
        (fun k => δ i k ≠ 0)).card : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
    refine le_trans ?_ (le_trans hGc hcard)
    have h1 : (log Y - log M) / A ≤ log (log T.den) := by
      have h2 := log_le_log (rpow_pos_of_pos (div_pos hY0 hM) _) hlden
      rw [log_rpow (div_pos hY0 hM), log_div hY0.ne' hM.ne'] at h2
      have e : (log Y - log M) / A = 1 / A * (log Y - log M) := by ring
      rw [e]; exact h2
    have h3 : (log Y - log M) / A / log τ ≤ log (log T.den) / log τ :=
      div_le_div_of_nonneg_right h1 hlτ.le
    have e : log Y / (A * log τ) - (C1 + log M / (A * log τ)) = (log Y - log M) / A / log τ - C1 := by
      rw [div_div, sub_div]; ring
    rw [e]; linarith
  -- all large `n`: add the marks before the last empty window and one mark per later window
  set lm : ℝ := min (log (l 0)) (log (l 1)) with hlm
  have hlm0 : 0 < lm := lt_min (hlog 0) (hlog 1)
  have hlml : ∀ i, lm ≤ log (l i) := by
    intro i
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  set Cc : ℝ := C1 + log M / (A * log τ) with hCc
  set j0 : ℕ := ⌈log Y1 / log R⌉₊ with hj0
  set K : ℝ := |log lm| / D + 2 + (j0 : ℝ) + |Cc| with hK
  set X1 : ℝ := max (R ^ j0) 1 with hX1
  have large : ∀ n : ℕ, X1 / lm ≤ n → 1 ≤ n →
      log n / D - K ≤ ∑ i, (((Icc 1 n).filter (fun k => δ i k ≠ 0)).card : ℝ) := by
    intro n hn hn1
    set X : ℝ := (n : ℝ) * lm with hX
    have hX1X : X1 ≤ X := by
      rw [div_le_iff₀ hlm0] at hn
      exact hn
    have hX1' : 1 ≤ X := le_trans (le_max_right _ _) hX1X
    have hX0 : 0 < X := lt_of_lt_of_le one_pos hX1'
    have hlX : 0 ≤ log X := log_nonneg hX1'
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    have hlXn : log X = log n + log lm := log_mul hnR.ne' hlm0.ne'
    have hplace : ∀ (i : Fin 2) (Z : ℝ), 0 ≤ Z → Z ≤ X → ⌊Z / log (l i)⌋₊ ≤ n := by
      intro i Z hZ0 hZ
      have h1 : Z / log (l i) ≤ n := by
        rw [div_le_iff₀ (hlog i)]
        exact le_trans hZ (mul_le_mul_of_nonneg_left (hlml i) (Nat.cast_nonneg _))
      exact Nat.floor_le_of_le h1
    set J : ℕ := ⌊log X / log R⌋₊ with hJ
    have hj0J : j0 ≤ J := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hlR]
      have h1 := log_le_log (pow_pos hR0 j0) (le_trans (le_max_left _ _) hX1X)
      rwa [log_pow] at h1
    have hJlow : log X / log R < (J : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpowlow : ∀ j, j0 ≤ j → Y1 ≤ R ^ j := by
      intro j hj
      have h1 : log Y1 / log R ≤ (j : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hj)
      rw [div_le_iff₀ hlR] at h1
      have hY10 : 0 < Y1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      rw [← exp_log hY10, ← exp_log (pow_pos hR0 j), log_pow]
      exact exp_le_exp.2 h1
    have hpowhigh : ∀ j, j < J → R ^ (j + 1) ≤ X := by
      intro j hj
      have h1 : ((j + 1 : ℕ) : ℝ) ≤ log X / log R :=
        le_trans (by exact_mod_cast hj) (Nat.floor_le (div_nonneg hlX hlR.le))
      rw [le_div_iff₀ hlR] at h1
      rw [← exp_log (pow_pos hR0 (j + 1)), log_pow, ← exp_log hX0]
      exact exp_le_exp.2 h1
    set Mk : Finset ((_ : Fin 2) × ℕ) :=
      univ.sigma (fun i => (Icc 1 n).filter (fun k => δ i k ≠ 0)) with hMk
    have hMkc : (Mk.card : ℝ) = ∑ i, (((Icc 1 n).filter (fun k => δ i k ≠ 0)).card : ℝ) := by
      rw [hMk, card_sigma, Nat.cast_sum]
    set Occ : ℕ → Prop := fun j => ∃ i : Fin 2, ∃ k : ℕ,
      R ^ j < (k : ℝ) * log (l i) ∧ (k : ℝ) * log (l i) ≤ R ^ (j + 1) ∧ δ i k ≠ 0 with hOcc
    have hwindows : ∀ a, (∀ j ∈ Finset.Ico a J, Occ j) →
        ∃ G ⊆ Mk, G.card = J - a ∧ ∀ p ∈ G, R ^ a < (p.2 : ℝ) * log (l p.1) := by
      intro a hall
      choose f g hg1 hg2 hg3 using hall
      set φ : {j // j ∈ Finset.Ico a J} → (_ : Fin 2) × ℕ := fun j => ⟨f j.1 j.2, g j.1 j.2⟩ with hφ
      have hinj : Function.Injective φ := by
        intro x y hxy
        have hmono : ∀ x y : {j // j ∈ Finset.Ico a J}, x.1 < y.1 →
            (g x.1 x.2 : ℝ) * log (l (f x.1 x.2)) < (g y.1 y.2 : ℝ) * log (l (f y.1 y.2)) := by
          intro x y hxy
          exact lt_of_le_of_lt (hg2 x.1 x.2)
            (lt_of_le_of_lt (pow_le_pow_right₀ hR1.le hxy) (hg1 y.1 y.2))
        have hval : (g x.1 x.2 : ℝ) * log (l (f x.1 x.2))
            = (g y.1 y.2 : ℝ) * log (l (f y.1 y.2)) :=
          congrArg (fun p : (_ : Fin 2) × ℕ => (p.2 : ℝ) * log (l p.1)) hxy
        rcases lt_trichotomy x.1 y.1 with h | h | h
        · exact absurd hval (hmono x y h).ne
        · exact Subtype.ext h
        · exact absurd hval (hmono y x h).ne'
      refine ⟨(Finset.Ico a J).attach.image φ, fun p hp => ?_, ?_, fun p hp => ?_⟩
      · obtain ⟨j, _, rfl⟩ := mem_image.1 hp
        have hj := Finset.mem_Ico.1 j.2
        have h1 := hg1 j.1 j.2
        have h2 := hg2 j.1 j.2
        have hk1 : 1 ≤ g j.1 j.2 := by
          rcases Nat.eq_zero_or_pos (g j.1 j.2) with h5 | h5
          · rw [h5, Nat.cast_zero, zero_mul] at h1
            exact absurd h1 (not_lt.2 (pow_nonneg hR0.le _))
          · exact h5
        have hkn : g j.1 j.2 ≤ n := by
          have h3 : (g j.1 j.2 : ℝ) * log (l (f j.1 j.2)) ≤ X := h2.trans (hpowhigh j.1 hj.2)
          have h4 : (g j.1 j.2 : ℝ) * lm ≤ (n : ℝ) * lm :=
            le_trans (mul_le_mul_of_nonneg_left (hlml _) (Nat.cast_nonneg _)) h3
          exact_mod_cast le_of_mul_le_mul_right h4 hlm0
        exact mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hk1, hkn⟩, hg3 j.1 j.2⟩⟩
      · rw [card_image_of_injective _ hinj, card_attach, Nat.card_Ico]
      · obtain ⟨j, _, rfl⟩ := mem_image.1 hp
        exact lt_of_le_of_lt (pow_le_pow_right₀ hR1.le (Finset.mem_Ico.1 j.2).1) (hg1 j.1 j.2)
    have hmain : log X / D - 2 - (j0 : ℝ) - |Cc| ≤ (Mk.card : ℝ) := by
      set Em : Finset ℕ := (Finset.Ico j0 J).filter (fun j => ¬ Occ j) with hEm
      have habs := abs_nonneg Cc
      have hj00 : (0 : ℝ) ≤ j0 := Nat.cast_nonneg _
      by_cases hE : Em.Nonempty
      · set j := Em.max' hE with hj
        have hjm := mem_filter.1 (Em.max'_mem hE)
        obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hjm.1
        have hlater : ∀ k ∈ Finset.Ico (j + 1) J, Occ k := by
          intro k hk
          obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
          by_contra h
          have h1 : k ∈ Em := mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, hk2⟩, h⟩
          have h2 := Em.le_max' k h1
          omega
        obtain ⟨G, hGs, hGc, hGp⟩ := hwindows (j + 1) hlater
        set Y : ℝ := R ^ j with hYd
        have hY1Y : Y1 ≤ Y := hpowlow j hj1
        have hY0 : 0 < Y := pow_pos hR0 j
        have hY1le : 1 ≤ Y := le_trans (le_max_right _ _) hY1Y
        have hRY : R * Y = R ^ (j + 1) := by rw [hYd, pow_succ']
        have h3 := key Y hY1Y (fun i k h1 h2 => by
          by_contra h
          exact hjm.2 ⟨i, k, h1, hRY ▸ h2, h⟩)
        have hYX : Y ≤ X := le_trans (pow_le_pow_right₀ hR1.le (Nat.le_succ j)) (hpowhigh j hj2)
        set H : Finset ((_ : Fin 2) × ℕ) :=
          univ.sigma (fun i => (Icc 1 ⌊Y / log (l i)⌋₊).filter (fun k => δ i k ≠ 0)) with hH
        have hHs : H ⊆ Mk := by
          intro p hp
          obtain ⟨h1, h2⟩ := mem_sigma.1 hp
          exact mem_sigma.2 ⟨h1, filter_subset_filter _
            (Finset.Icc_subset_Icc_right (hplace p.1 Y hY0.le hYX)) h2⟩
        have hdisj : Disjoint H G := by
          rw [Finset.disjoint_left]
          intro p hpH hpG
          obtain ⟨_, h4⟩ := mem_sigma.1 hpH
          have h5 := (Finset.mem_Icc.1 (mem_filter.1 h4).1).2
          have h6 : (p.2 : ℝ) * log (l p.1) ≤ Y :=
            (le_div_iff₀ (hlog _)).1 (le_trans (by exact_mod_cast h5)
              (Nat.floor_le (div_nonneg hY0.le (hlog _).le)))
          have h7 := hGp p hpG
          have h8 : Y ≤ R ^ (j + 1) := pow_le_pow_right₀ hR1.le (Nat.le_succ j)
          linarith
        have h4 : H.card + G.card ≤ Mk.card := by
          rw [← card_union_of_disjoint hdisj]
          exact card_le_card (union_subset hHs hGs)
        have hHc : (H.card : ℝ)
            = ∑ i, (((Icc 1 ⌊Y / log (l i)⌋₊).filter (fun k => δ i k ≠ 0)).card : ℝ) := by
          rw [hH, card_sigma, Nat.cast_sum]
        have h5 : (H.card : ℝ) + (G.card : ℝ) ≤ (Mk.card : ℝ) := by exact_mod_cast h4
        have h6 : (G.card : ℝ) = (J : ℝ) - (j : ℝ) - 1 := by
          rw [hGc, Nat.cast_sub (show j + 1 ≤ J by omega)]
          push_cast
          ring
        have hlY : log Y = (j : ℝ) * log R := by rw [hYd, log_pow]
        have hlY0 : 0 ≤ log Y := log_nonneg hY1le
        have hlYX : log Y ≤ log X := log_le_log hY0 hYX
        have h7 : (log X - log Y) / D ≤ (log X - log Y) / log R :=
          div_le_div_of_nonneg_left (by linarith) hlR (le_max_right _ _)
        have h8 : log Y / D ≤ log Y / (A * log τ) :=
          div_le_div_of_nonneg_left hlY0 hAτ (le_max_left _ _)
        have h9 : (log X - log Y) / log R = log X / log R - (j : ℝ) := by
          rw [sub_div, hlY, mul_div_cancel_right₀ _ hlR.ne']
        have h10 : log X / D = (log X - log Y) / D + log Y / D := by
          rw [← add_div, sub_add_cancel]
        have h11 := le_abs_self Cc
        linarith
      · have hall : ∀ k ∈ Finset.Ico j0 J, Occ k := by
          intro k hk
          by_contra h
          exact hE ⟨k, mem_filter.2 ⟨hk, h⟩⟩
        obtain ⟨G, hGs, hGc, _⟩ := hwindows j0 hall
        have h1 : (G.card : ℝ) ≤ (Mk.card : ℝ) := by exact_mod_cast card_le_card hGs
        have h2 : (G.card : ℝ) = (J : ℝ) - (j0 : ℝ) := by rw [hGc, Nat.cast_sub hj0J]
        have h3 : log X / D ≤ log X / log R :=
          div_le_div_of_nonneg_left hlX hlR (le_max_right _ _)
        linarith
    rw [hMkc] at hmain
    have h7 : log n / D - |log lm| / D ≤ log X / D := by
      rw [← sub_div, hlXn]
      refine div_le_div_of_nonneg_right ?_ hD0.le
      have := neg_abs_le (log lm)
      linarith
    rw [hK]
    linarith
  -- small `n` are absorbed by the constant
  set N1 : ℕ := ⌈X1 / lm⌉₊ with hN1
  refine ⟨max K (log (N1 + 1) / D), fun n hn => ?_⟩
  have hsum0 : (0 : ℝ) ≤ ∑ i, (((Icc 1 n).filter (fun k => δ i k ≠ 0)).card : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  by_cases hbig : X1 / lm ≤ n
  · have h1 := large n hbig hn
    have h2 := le_max_left K (log (N1 + 1) / D)
    linarith
  · have h1 : (n : ℝ) ≤ (N1 : ℝ) + 1 :=
      le_trans (le_of_lt (not_le.1 hbig)) (le_trans (Nat.le_ceil _) (le_add_of_nonneg_right zero_le_one))
    have h2 : log n / D ≤ log (N1 + 1) / D :=
      div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast hn) h1) hD0.le
    have h3 := le_max_right K (log (N1 + 1) / D)
    linarith

/-- **Theorem 6.22, digit changes.** -/
theorem all_heights_changes (l : Fin 2 → ℕ) (hl : ∀ t, 2 ≤ l t) (hind : lamAll l < 1)
    (R : ℝ) (hR : 2 - lamAll l < R) (τ : ℝ) (hτ1 : 1 < τ)
    (hτ : ∀ (i : Fin 2) (r : ℕ), r.Prime → r ∣ l i →
      log (l i) ≤ (τ - 1) * ((l i).factorization r) * log r)
    (ξ : ℝ) (hξ : Irrational ξ) (A M : ℝ) (hA : 1 ≤ A) (hM : 0 < M) (h0 : ℕ)
    (happ : ∀ h : ℕ, h0 ≤ h → ∀ z : ℤ, exp (-(M * (log h) ^ A)) ≤ |ξ - (z : ℝ) / (h : ℝ)|) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      log n / max (A * log τ) (log R) - C ≤ ∑ i, (DC (l i) ξ n : ℝ) := by
  have hwb : ∀ i, l i - 1 ≠ 0 := fun i => by have := hl i; omega
  have hcast : ∀ i, ((l i - 1 : ℕ) : ℚ) = (l i : ℚ) - 1 := fun i => by
    rw [Nat.cast_sub (by have := hl i; omega), Nat.cast_one]
  obtain ⟨C, h⟩ := all_heights_marks l hl hind R hR τ hτ1 hτ ξ hξ A M hA hM h0 happ
    (Lc l) (Lc_ne_zero l hl) (fun i => l i - 1) hwb (fun i => Nat.sub_le _ _)
    (fun i => alphaDC (l i) ξ) (fun i => approxDC (hl i) ξ)
    (fun i n => inLat_approx l hl i (approxDC (hl i) ξ) n)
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
  refine ⟨C, fun n hn => (h n hn).trans_eq (sum_congr rfl fun i _ => ?_)⟩
  unfold DC
  congr 2
  refine filter_congr fun k _ => ?_
  rw [Ne, sub_eq_zero, eq_comm]

/-- **Theorem 6.22, non-zero digits.** -/
theorem all_heights_nonzero (l : Fin 2 → ℕ) (hl : ∀ t, 2 ≤ l t) (hind : lamAll l < 1)
    (R : ℝ) (hR : 2 - lamAll l < R) (τ : ℝ) (hτ1 : 1 < τ)
    (hτ : ∀ (i : Fin 2) (r : ℕ), r.Prime → r ∣ l i →
      log (l i) ≤ (τ - 1) * ((l i).factorization r) * log r)
    (ξ : ℝ) (hξ : Irrational ξ) (A M : ℝ) (hA : 1 ≤ A) (hM : 0 < M) (h0 : ℕ)
    (happ : ∀ h : ℕ, h0 ≤ h → ∀ z : ℤ, exp (-(M * (log h) ^ A)) ≤ |ξ - (z : ℝ) / (h : ℝ)|) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      log n / max (A * log τ) (log R) - C ≤ ∑ i, (NZ (l i) ξ n : ℝ) := by
  have hlat : ∀ (i : Fin 2) (n : ℕ), InLat (1 * l i ^ n) (alphaNZ (l i) ξ n) := by
    intro i n
    refine ⟨⌊ξ * (l i : ℝ) ^ n⌋, ?_⟩
    have h0 : ((l i : ℚ)) ^ n ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (show l i ≠ 0 by have := hl i; omega))
    simp only [alphaNZ, one_mul, Nat.cast_pow]
    rw [div_mul_cancel₀ _ h0]
  obtain ⟨C, h⟩ := all_heights_marks l hl hind R hR τ hτ1 hτ ξ hξ A M hA hM h0 happ
    1 one_ne_zero (fun _ => 1) (fun _ => one_ne_zero) (fun i => by have := hl i; omega)
    (fun i => alphaNZ (l i) ξ) (fun i => approxNZ (hl i) ξ) hlat
    (fun i j => digit (l i) ξ j)
    (fun i j hj => by
      have h1 := digit_range (hl i) ξ hj
      rw [abs_lt]
      exact ⟨by omega, by omega⟩)
    (fun i j hj => by rw [alphaNZ_sub (hl i) ξ hj, Nat.cast_one, one_mul])
    (fun i => ⟨⌊ξ * (l i : ℝ) ^ 0⌋, by simp only [alphaNZ, pow_zero, div_one, Nat.cast_one]⟩)
  exact ⟨C, h⟩

end TwoPrimesFlag
