import LeanCheck.TwoPrimesCountRun
import LeanCheck.TwoPrimesCountOutside

/-!
# TwoPrimes: the exceptional heights, counted (Theorem 6.25 of the article)

`counted`: if `R` is above the critical ratio, then for every `K` there are heights `exp(C (K+2)^2)`
and at most `exp(C (K+2) log (K+2))` intervals `[y, C (K+2)^3 y)` outside which every real number
with at most `K` marks in `(Y, RY]` has a height `c` in `[Y, RY]` at which the cuts of all the bases
are equal and within `P exp(-βY)` of it.

The interval form of the quantitative subspace theorem is the **hypothesis** `IntervalThm`.
-/

namespace TwoPrimesFlag

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

variable {s : ℕ}

set_option maxHeartbeats 4000000 in
-- the constants of the theorem, and its assembly from the parts
theorem counted (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hIT : IntervalThm (primes l)) (L : ℕ) (hL : L ≠ 0) (R : ℝ) (hR : 1 < R) (habove : Above l R)
    (β : ℝ) (hβR : β < R) (P : ℝ) (hP : ∀ i, (l i : ℝ) ≤ P) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, ∃ ys : Finset ℝ,
      (ys.card : ℝ) ≤ exp (C * ((K : ℝ) + 2) * log ((K : ℝ) + 2)) ∧
      ∀ Y : ℝ, exp (C * ((K : ℝ) + 2) ^ 2) ≤ Y →
        (∀ y ∈ ys, ¬(y ≤ Y ∧ Y < C * ((K : ℝ) + 2) ^ 3 * y)) →
        ∀ ξ : ℝ, ∀ α : Fin s → ℕ → ℚ,
          (∀ i, Approx (l i) ξ (α i)) → (∀ i n, InLat (L * l i ^ n) (α i n)) →
          ∀ F : Finset (Fin s × ℕ), F.card ≤ K →
            (∀ (i : Fin s) (j : ℕ), Y < (j : ℝ) * log (l i) → (j : ℝ) * log (l i) ≤ R * Y →
              α i j - α i (j - 1) ≠ 0 → (i, j) ∈ F) →
            ∃ c : ℝ, Y ≤ c ∧ c ≤ R * Y ∧ ∃ T : ℚ,
              (∀ i, α i ⌊c / log (l i)⌋₊ = T) ∧ |ξ - (T : ℝ)| ≤ P * exp (-(β * Y)) := by
  classical
  have hs0 : 0 < s := by omega
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs0⟩, mem_univ _⟩
  set i0 : Fin s := ⟨0, hs0⟩ with hi0
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hP2 : (2 : ℝ) ≤ P := le_trans (by exact_mod_cast hl i0) (hP i0)
  have hP0 : 0 ≤ P := by linarith
  obtain ⟨T, hT1, hT2, hTR, hTb⟩ := above_gap hl hs hR habove
  have hlog : ∀ i, 0 < log (l i) := fun i =>
    log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
  have hl0 : ∀ i, l i ≠ 0 := fun i => by have := hl i; omega
  have hLR : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.pos_of_ne_zero hL
  set δ0 : ℝ := min ((R - T) / 4) (min (R - β) ((R - 1) / 4)) with hδ0
  have hδ0pos : 0 < δ0 := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδ1 : δ0 ≤ (R - T) / 4 := min_le_left _ _
  have hδ2 : δ0 ≤ R - β := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ3 : δ0 ≤ (R - 1) / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨p, hpdef⟩ : ∃ p : ℕ, p = (primes l).card := ⟨_, rfl⟩
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  set En : ℕ := ∑ i, (l i - 1) ^ 2 with hEn
  obtain ⟨C0, hC0⟩ := log_gcdA hl (univ : Finset (Fin s)) hne
  set lc := lam l univ hne with hlc
  have hlc0 : 0 ≤ lc := lam_nonneg l univ hne
  have hlc1 : lc ≤ 1 := lam_le_one hl univ hne
  have hlcAll : lamAll l = lc := dif_pos hne
  set C2 : ℝ := exp C0 + 2 * P with hC2
  have hC20 : 0 < C2 := by have := exp_pos C0; rw [hC2]; linarith
  set C9 : ℝ := (s : ℝ) * R + R + 1 with hC9def
  have hsR0 : 0 ≤ (s : ℝ) * R := mul_nonneg (by linarith) (by linarith)
  have hC9R : R ≤ C9 := by rw [hC9def]; linarith
  have hC90 : 0 ≤ C9 := by linarith
  have hδC : δ0 ≤ C9 := le_trans hδ3 (by linarith)
  set M : ℝ := 4 * s * ((p : ℝ) + 1) / δ0 + 1 with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 4 * (s : ℝ) * ((p : ℝ) + 1) / δ0 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hδ0pos.le
    rw [hM]; linarith
  set Bc : ℕ := (s + 1) * (Lg l * (En + 2) + 1) + L + ⌈C2⌉₊ + 4 * (⌈P⌉₊ + 1) * (s + 1) with hBc
  set Kc : ℝ := (L : ℝ) * (C2 + 2 * P + 2) with hKc
  have hKc1 : 1 ≤ Kc := one_le_mul_of_one_le_of_one_le hL1 (by linarith)
  -- constants for the final bounds
  set a1 : ℝ := 16 * s * (C9 + 1) * ((p : ℝ) + 1) / δ0 with ha1
  have ha10 : 0 ≤ a1 :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hδ0pos.le
  set cΩ : ℝ := 3 * s * ((p : ℝ) + 2) * a1 with hcΩ
  have hcΩ0 : 0 ≤ cΩ := mul_nonneg (mul_nonneg (by linarith) (by linarith)) ha10
  set cm : ℝ := 100000 + (s : ℝ) * 4 + 10 * s + 2 * a1 + cΩ + 20 with hcm
  set a2 : ℝ := 2 * (C9 + 1) * M + 4 with ha2
  have ha24 : 4 ≤ a2 := by
    have : 0 ≤ 2 * (C9 + 1) * M := mul_nonneg (by linarith) (by linarith)
    rw [ha2]; linarith
  set cD : ℝ := (s : ℝ) * (2 * (En : ℝ) + 1) + 2 * (s : ℝ) ^ 2 * ((p : ℝ) + 1) * (a2 / log 2 + 2)
    + 1 with hcD
  set cT : ℝ := 200 + 5 * ((s : ℝ) + 1) + ((s : ℝ) + 1) * ((p : ℝ) + 3) * s
    + (4 * ((s : ℝ) + 1) ^ 2 + 16 * s) * s + 1 / δ0 + 1 + (Bc : ℝ) + 1 with hcT
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hcD0 : 0 ≤ cD := by
    have h1 : 0 ≤ (s : ℝ) * (2 * (En : ℝ) + 1) := mul_nonneg (by linarith) (by positivity)
    have h2 : 0 ≤ 2 * (s : ℝ) ^ 2 * ((p : ℝ) + 1) * (a2 / log 2 + 2) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith))
        (add_nonneg (div_nonneg (by linarith) hlog2.le) (by norm_num))
    rw [hcD]; linarith
  have hcm0 : 0 ≤ cm := by rw [hcm]; linarith
  have hcT0 : 0 ≤ cT := by
    have h1 : 0 ≤ ((s : ℝ) + 1) * ((p : ℝ) + 3) * s :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have h2 : 0 ≤ (4 * ((s : ℝ) + 1) ^ 2 + 16 * s) * s :=
      mul_nonneg (by positivity) (by linarith)
    have h3 : 0 ≤ 1 / δ0 := div_nonneg zero_le_one hδ0pos.le
    have h4 : (0 : ℝ) ≤ Bc := Nat.cast_nonneg _
    rw [hcT]; linarith
  set Cf : ℝ := cT + Kc + cΩ + (cD + cm + s + 2) / log 2 + cD + 1 with hCf
  have hCfpos : 0 < Cf := by
    have : 0 ≤ (cD + cm + s + 2) / log 2 := div_nonneg (by linarith) hlog2.le
    rw [hCf]; linarith
  refine ⟨Cf, hCfpos, fun K => ?_⟩
  have hKR : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  set k2 : ℝ := (K : ℝ) + 2 with hk2
  have hk22 : 2 ≤ k2 := by rw [hk2]; linarith
  have hk21 : 1 ≤ k2 := by linarith
  have hlogk : log 2 ≤ log k2 := log_le_log two_pos hk22
  have hlogk0 : 0 < log k2 := lt_of_lt_of_le hlog2 hlogk
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by linarith
  set ρ : ℝ := δ0 / ((K : ℝ) + 1) with hρ
  have hρ0 : 0 < ρ := div_pos hδ0pos hK1
  set μ : ℝ := 1 / (M * k2 ^ 2) with hμ
  have hMk : 1 ≤ M * k2 ^ 2 := one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ hk21)
  have hμ0 : 0 < μ := div_pos one_pos (lt_of_lt_of_le one_pos hMk)
  have hμ1 : μ ≤ 1 := (div_le_one (lt_of_lt_of_le one_pos hMk)).2 hMk
  set N : ℕ := s + K with hN
  have hNR : (N : ℝ) = (s : ℝ) + K := by rw [hN]; push_cast; rfl
  have hNs : (N : ℝ) ≤ s * k2 := by
    have h1 : (K : ℝ) * 1 ≤ (K : ℝ) * s := mul_le_mul_of_nonneg_left (by linarith) hKR
    have e1 : (s : ℝ) * k2 = (K : ℝ) * s + 2 * s := by rw [hk2]; ring
    rw [hNR, e1]
    linarith
  have hN2 : (2 : ℝ) ≤ N := by rw [hNR]; linarith
  have hμN : ((s + K : ℕ) : ℝ) * ((primes l).card + 1) * μ ≤ ρ / 4 :=
    by rw [← hpdef]; exact mu_small s K p δ0 ρ μ M k2 hs0 hδ0pos hM hM1 hk2 hρ hμ
  -- the sizes
  set B0 : ℕ := Bc * (K + 2) with hB0
  obtain ⟨hB0N, hB0Lg, hB0L, hB0C, hB0P, hB02⟩ :=
    B0_facts s K En L (Lg l) Bc B0 C2 P hs0 hP0 hBc hB0
  obtain ⟨Bk, hBk⟩ : ∃ b : ℕ, b = ⌈(C9 + 1) / μ⌉₊ := ⟨_, rfl⟩
  -- the descent, for all data
  have hdata := fun d : TData l K En Bk =>
    data_run l hl hs L hL P hP0 C2 lc hC20 hlcAll R T δ0 hR hT1 hT2 hTR hTb hδ0pos hδ1 K ρ μ C9
      hρ hμ0 hμN hC9R (Nat.le_of_lt_succ d.1.1.2) (fun t => (d.1.2 t).1)
      (fun t => (((d.1.2 t).2.1 : ℤ) : ℚ) / ((l (d.1.2 t).1 : ℚ) - 1)) En
      (fun t => ((d.1.2 t).2.1 : ℤ)) (fun t => abs_le.2 (Finset.mem_Icc.1 (d.1.2 t).2.2))
      (fun _ => rfl) i0 hIT B0 hB0N hB0Lg hB0L hB0C hB0P hB02 (toKS (primes l) d.2) N p hN hpdef
  choose seqf zsf h0 hc hz0 hrun using hdata
  have hcDCf : (cD + cm + s + 2) / log 2 + cD ≤ Cf := by
    rw [hCf]; linarith
  have hcTCf : cT ≤ Cf := by
    have : 0 ≤ (cD + cm + s + 2) / log 2 := div_nonneg (by linarith) hlog2.le
    rw [hCf]; linarith
  have hKcCf : Kc ≤ Cf := by
    have : 0 ≤ (cD + cm + s + 2) / log 2 := div_nonneg (by linarith) hlog2.le
    rw [hCf]; linarith
  have hcΩCf : cΩ ≤ Cf := by
    have : 0 ≤ (cD + cm + s + 2) / log 2 := div_nonneg (by linarith) hlog2.le
    rw [hCf]; linarith
  refine ⟨univ.biUnion fun d : TData l K En Bk => (range (N + 1)).biUnion fun n => zsf d n,
    ?_, ?_⟩
  · exact count_K l K N p En Bk δ0 C9 M μ ρ k2 a1 cΩ cm a2 cD Cf hs0 hsR hpdef hδ0pos hδC hC90
      hM1 hμ hμ0 hρ hk2 hN ha1 hcΩ hcm ha2 hBk hcD hcDCf zsf hc
  · intro Y hY hout ξ α hApp hLat F hF hFm
    suffices h : ∃ c : ℝ, Y ≤ c ∧ c ≤ R * Y ∧
        (∀ i, α i ⌊c / log (l i)⌋₊ = α i0 ⌊c / log (l i0)⌋₊) ∧
        |ξ - (α i0 ⌊c / log (l i0)⌋₊ : ℝ)| ≤ P * exp (-(β * Y)) by
      obtain ⟨c, h1, h2, h3, h4⟩ := h
      exact ⟨c, h1, h2, _, h3, h4⟩
    refine outside_K l hl hs0 L hL R β P hP hP0 δ0 ρ C0 lc C2 C9 Kc hδ0pos hδ2 hδ3 hR K En hEn
      hρ hne hlc hC0 hC2 hC9def hKc hKc1 i0 hsR p N Bc B0 Bk μ k2 a1 cΩ cT Cf hk2 hN hB0 hB02
      hcT ha1 hcΩ hμ0 hμ1 hC90 hBk hCfpos hcTCf hKcCf hcΩCf _ seqf zsf h0 ?_ hz0 hrun Y hY hout
      ξ α hApp hLat F hF hFm
    intro d n hn y hy
    exact mem_biUnion.2 ⟨d, mem_univ _, mem_biUnion.2 ⟨n, mem_range.2 (by omega), hy⟩⟩

end TwoPrimesFlag
