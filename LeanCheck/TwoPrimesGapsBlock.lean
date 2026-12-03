import LeanCheck.TwoPrimesGaps
import LeanCheck.TwoPrimesShortBlock

/-!
# TwoPrimes: three bases, every late block `[A, (1+θ) A]` has a height without a short relation

Notation as in `TwoPrimesInfOften`.  The theorem of Evertse on sums of `S`-units is assumed, for sums
of three terms, in the form `TwoPrimesShortBlock.EvertseUpTo`.  If `0 ≤ a`, `2 * Pm ^ 2 * a ^ 2 < 1` and
`0 < θ`, then for all large `A` there is `Y` in `[A, (1+θ) A]` at which every integer relation `r ≠ 0`
has an entry of modulus larger than `a * exp (Y / 2)`.  This is part (b) of the proposition `prop:gaps`
of TwoPrimesIV.
-/

namespace TwoPrimesGapsBlock

open TwoPrimesInfOften TwoPrimesGaps TwoPrimesTwoGap TwoPrimesShortBlock

variable {p : Fin 3 → ℕ} {Pm : ℕ}

set_option maxHeartbeats 1000000 in
-- the argument up to the primitive vector `c` is that of `short_height_in_block`
theorem short_height_in_short_block (hp : ∀ i, 2 ≤ p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hP : ∀ i, p i ≤ Pm)
    (hE : EvertseUpTo (∏ i, p i) 3) (a : ℝ) (ha : 0 ≤ a)
    (hsmall : 2 * (Pm : ℝ) ^ 2 * a ^ 2 < 1) (θ : ℝ) (hθ : 0 < θ) :
    ∃ A0 : ℝ, ∀ A : ℝ, A0 ≤ A → ∃ Y, A ≤ Y ∧ Y ≤ (1 + θ) * A ∧ ∀ r : Fin 3 → ℤ, r ≠ 0 →
      (∑ i, r i * (p i : ℤ) ^ ⌊Y / Real.log (p i)⌋₊) = 0 →
      ∃ i, a * Real.exp (Y / 2) < |(r i : ℝ)| := by
  set μ : ℝ := min θ 1 with hμ
  have hμ0 : 0 < μ := lt_min hθ one_pos
  have hμθ : μ ≤ θ := min_le_left _ _
  have hμ1 : μ ≤ 1 := min_le_right _ _
  set d : ℝ := 1 - μ / 2 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hd1 : d < 1 := by rw [hd]; linarith
  obtain ⟨κ, hκ, hEv⟩ := hE d hd0 hd1
  have hPm2 : 2 ≤ Pm := le_trans (hp 0) (hP 0)
  have hPmR : (0 : ℝ) < Pm := by exact_mod_cast (show 0 < Pm by omega)
  set K : ℝ := (Pm : ℝ) ^ 3 / κ with hK
  have hK0 : 0 < K := div_pos (pow_pos hPmR 3) hκ
  have hθ2 : (0 : ℝ) < 3 * (θ / 2) := by linarith
  refine ⟨max 0 (2 * Real.log K / (3 * (θ / 2))) + 1, fun A hA0 => ?_⟩
  have hA : 0 ≤ A := by
    have := le_max_left (0 : ℝ) (2 * Real.log K / (3 * (θ / 2)))
    linarith
  have hAK : 2 * Real.log K < A * (3 * (θ / 2)) := by
    have h1 := le_max_right (0 : ℝ) (2 * Real.log K / (3 * (θ / 2)))
    have h2 : 2 * Real.log K / (3 * (θ / 2)) < A := by linarith
    exact (div_lt_iff₀ hθ2).1 h2
  set B1 : ℝ := (1 + θ) * A with hB1def
  have hA2 : A ≤ B1 := by
    have : 0 ≤ θ * A := mul_nonneg hθ.le hA
    rw [hB1def]; linarith
  have hB10 : 0 ≤ B1 := le_trans hA hA2
  by_contra hcon
  push Not at hcon
  set N0 : ℕ := ⌊Real.exp A⌋₊ with hN0def
  set N1 : ℕ := ⌊Real.exp B1⌋₊ with hN1def
  have hN01 : 1 ≤ N0 := by
    rw [hN0def]; exact Nat.le_floor (by simpa using Real.one_le_exp hA)
  have hN0N1 : N0 ≤ N1 := Nat.floor_le_floor (Real.exp_le_exp.mpr hA2)
  have hN0le : (N0 : ℝ) ≤ Real.exp A := Nat.floor_le (Real.exp_pos _).le
  have hN1le : (N1 : ℝ) ≤ Real.exp B1 := Nat.floor_le (Real.exp_pos _).le
  -- the height at which the relation for the integer height `N` is taken
  let h : ℕ → ℝ := fun N => max A (Real.log N)
  have hge : ∀ N, A ≤ h N := fun N => le_max_left _ _
  have hle : ∀ N, 1 ≤ N → N ≤ N1 → h N ≤ B1 := by
    intro N hN hN1'
    refine max_le hA2 ?_
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Real.log_le_iff_le_exp hNpos]
    exact le_trans (by exact_mod_cast hN1') hN1le
  have hfloor : ∀ N, N0 ≤ N → ⌊Real.exp (h N)⌋₊ = N := by
    intro N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (le_trans hN01 hN)
    have e : Real.exp (h N) = max (Real.exp A) N := by
      show Real.exp (max A (Real.log N)) = _
      rw [Real.exp_monotone.map_max, Real.exp_log hNpos]
    rw [e, Nat.floor_mono.map_max, Nat.floor_natCast, ← hN0def]
    exact max_eq_right hN
  have hexps : ∀ N, N0 ≤ N → ∀ i, ⌊h N / Real.log (p i)⌋₊ = Nat.log (p i) N := by
    intro N hN i
    have h0 : 0 ≤ h N := le_trans hA (hge N)
    have h1 : (1 : ℝ) ≤ Real.exp (h N) := Real.one_le_exp h0
    have h2 : Real.logb (p i) (Real.exp (h N)) = h N / Real.log (p i) := by
      rw [Real.logb, Real.log_exp]
    have h3 : ⌊Real.logb (p i) (Real.exp (h N))⌋ = (Nat.log (p i) N : ℤ) := by
      rw [Real.floor_logb_natCast (Real.exp_pos _).le, Int.log_of_one_le_right _ h1, hfloor N hN]
    rw [← h2, ← Int.floor_toNat, h3, Int.toNat_natCast]
  have key : ∀ N, N0 ≤ N → N ≤ N1 → ∃ r : Fin 3 → ℤ, r ≠ 0 ∧
      r 0 * Q p N 0 + r 1 * Q p N 1 + r 2 * Q p N 2 = 0 ∧
      ∀ i, |(r i : ℝ)| ≤ a * Real.exp (h N / 2) := by
    intro N hN hN1'
    obtain ⟨r, hr0, hrs, hrb⟩ := hcon (h N) (hge N) (hle N (le_trans hN01 hN) hN1')
    refine ⟨r, hr0, ?_, hrb⟩
    simpa [Fin.sum_univ_three, hexps N hN, Q] using hrs
  have pick : ∀ N, ∃ r : Fin 3 → ℤ, N0 ≤ N → N ≤ N1 → r ≠ 0 ∧
      r 0 * Q p N 0 + r 1 * Q p N 1 + r 2 * Q p N 2 = 0 ∧
      ∀ i, |(r i : ℝ)| ≤ a * Real.exp (h N / 2) := by
    intro N
    by_cases hN : N0 ≤ N ∧ N ≤ N1
    · obtain ⟨r, hr⟩ := key N hN.1 hN.2
      exact ⟨r, fun _ _ => hr⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hN⟩
  choose r hr using pick
  let B : ℕ → ℝ := fun N => a * Real.exp (h N / 2)
  have hB0 : ∀ N, 0 ≤ B N := fun N => mul_nonneg ha (Real.exp_pos _).le
  have hB2 : ∀ N, B N ^ 2 = a ^ 2 * Real.exp (h N) := by
    intro N
    have e : Real.exp (h N / 2) ^ 2 = Real.exp (h N) := by rw [sq, ← Real.exp_add, add_halves]
    show (a * Real.exp (h N / 2)) ^ 2 = _
    rw [mul_pow, e]
  let w : ℕ → Fin 3 → ℤ := fun N i => r N i * Q p N i
  have wne : ∀ N, N0 ≤ N → N ≤ N1 → w N ≠ 0 := by
    intro N hN hN1'
    obtain ⟨k, hk⟩ := Function.ne_iff.mp (hr N hN hN1').1
    exact Function.ne_iff.mpr ⟨k, mul_ne_zero hk (Q_pos hp N k).ne'⟩
  have hstep : ∀ N, N0 ≤ N → N < N1 → Par (w N) (w (N + 1)) := by
    intro N hN hNlt
    have hN' : N0 ≤ N + 1 := by omega
    have hA1 : A ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      rw [Real.le_log_iff_exp_le hpos]
      have h1 : Real.exp A < (N0 : ℝ) + 1 := by rw [hN0def]; exact Nat.lt_floor_add_one _
      have h2 : (N0 : ℝ) ≤ N := by exact_mod_cast hN
      push_cast
      linarith
    have hS : h (N + 1) = Real.log ((N + 1 : ℕ) : ℝ) := max_eq_right hA1
    have hBmono : B N ≤ B (N + 1) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha
      have : h N ≤ h (N + 1) := by
        refine max_le_max le_rfl (Real.log_le_log ?_ ?_)
        · exact_mod_cast (le_trans hN01 hN)
        · exact_mod_cast Nat.le_succ N
      linarith
    have hBS : B (N + 1) ^ 2 = a ^ 2 * ((N + 1 : ℕ) : ℝ) := by
      rw [hB2, hS, Real.exp_log (by positivity)]
    exact step hp hco hP hsmall (by omega) (hr N hN hNlt.le).2.1 (hr (N + 1) hN' hNlt).2.1
      (hr N hN hNlt.le).2.2 (hr (N + 1) hN' hNlt).2.2 (hB0 N) hBmono hBS
  have inv : ∀ N, N0 ≤ N → N ≤ N1 → Par (w N0) (w N) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => intro _ i j; ring
    | succ N hN ih =>
      intro hN1'
      exact (ih (by omega)).trans (hstep N hN (by omega)) (wne N hN (by omega))
  -- no entry of `w N0` vanishes
  have hgt0 : h N0 = A := by
    refine max_eq_left ?_
    have : (0 : ℝ) < N0 := by exact_mod_cast hN01
    rw [Real.log_le_iff_le_exp this]
    exact hN0le
  have hz : ∀ l, w N0 l ≠ 0 := by
    intro l hl
    have hrl : r N0 l = 0 := (mul_eq_zero.mp hl).resolve_right (Q_pos hp N0 l).ne'
    obtain ⟨hne, hrel, hb⟩ := hr N0 le_rfl hN0N1
    have hXQ : ∀ k, Real.exp A < (Q p N0 k : ℝ) * Pm := by
      intro k
      have h1 : Real.exp A < (N0 : ℝ) + 1 := by rw [hN0def]; exact Nat.lt_floor_add_one _
      have h2 : (N0 : ℤ) + 1 ≤ Q p N0 k * Pm := by
        have := N_lt_Q hp hP N0 k
        omega
      have h3 : (N0 : ℝ) + 1 ≤ (Q p N0 k : ℝ) * Pm := by exact_mod_cast h2
      linarith
    have two : ∀ j k : Fin 3, j ≠ k → r N0 j * Q p N0 j + r N0 k * Q p N0 k = 0 →
        (∀ i, i ≠ j → i ≠ k → r N0 i = 0) → False := by
      intro j k hjk hsum hrest
      refine two_term' hp hco hsmall (Real.one_le_exp hA) (hXQ k) hjk hsum ?_ (hb j) ?_
      · by_contra hc
        push Not at hc
        apply hne
        funext i
        by_cases hij : i = j
        · rw [hij]; exact hc.1
        by_cases hik : i = k
        · rw [hik]; exact hc.2
        exact hrest i hij hik
      · have := hB2 N0
        rw [hgt0] at this
        simpa [B] using this
    fin_cases l
    · simp at hrl
      refine two 1 2 (by decide) (by simpa [hrl] using hrel) ?_
      intro i h1 h2
      fin_cases i <;> simp_all
    · simp at hrl
      refine two 0 2 (by decide) (by simpa [hrl] using hrel) ?_
      intro i h1 h2
      fin_cases i <;> simp_all
    · simp at hrl
      refine two 0 1 (by decide) (by simpa [hrl] using hrel) ?_
      intro i h1 h2
      fin_cases i <;> simp_all
  -- `w N0 = g * c` with `c` primitive, and `w N1 = lam * c`
  set g12 : ℤ := (Int.gcd (w N0 1) (w N0 2) : ℤ) with hg12
  set g : ℤ := (Int.gcd (w N0 0) g12 : ℤ) with hg
  have hg0 : g ∣ w N0 0 := Int.gcd_dvd_left _ _
  have hg1 : g ∣ w N0 1 := dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
  have hg2 : g ∣ w N0 2 := dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
  have hgne : g ≠ 0 := by
    intro h0
    rw [h0] at hg0
    exact hz 0 (zero_dvd_iff.mp hg0)
  have hgpos : 0 < g := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hgne)
  obtain ⟨c0, hc0⟩ := hg0
  obtain ⟨c1, hc1⟩ := hg1
  obtain ⟨c2, hc2⟩ := hg2
  set c : Fin 3 → ℤ := ![c0, c1, c2] with hc
  have hwc : ∀ i, w N0 i = g * c i := by
    intro i
    fin_cases i
    · simpa [hc] using hc0
    · simpa [hc] using hc1
    · simpa [hc] using hc2
  obtain ⟨x0, x1, x2, hbez⟩ : ∃ x0 x1 x2 : ℤ, c 0 * x0 + c 1 * x1 + c 2 * x2 = 1 := by
    obtain ⟨s', t', e1⟩ : ∃ s t : ℤ, g12 = w N0 1 * s + w N0 2 * t :=
      ⟨_, _, Int.gcd_eq_gcd_ab _ _⟩
    obtain ⟨u, v, e2⟩ : ∃ u v : ℤ, g = w N0 0 * u + g12 * v :=
      ⟨_, _, Int.gcd_eq_gcd_ab _ _⟩
    refine ⟨u, s' * v, t' * v, ?_⟩
    have e4 : g = w N0 0 * u + (w N0 1 * s' + w N0 2 * t') * v := by
      rw [← e1]; exact e2
    have e3 : g * 1 = g * (c 0 * u + c 1 * (s' * v) + c 2 * (t' * v)) := by
      rw [mul_one]
      refine e4.trans ?_
      rw [hwc 0, hwc 1, hwc 2]
      ring
    exact (mul_left_cancel₀ hgne e3).symm
  have hpar1 := inv N1 hN0N1 le_rfl
  set lam : ℤ := w N1 0 * x0 + w N1 1 * x1 + w N1 2 * x2 with hlam
  have hprop : ∀ i j, w N1 i * c j = w N1 j * c i := by
    intro i j
    have h1 := hpar1 j i
    rw [hwc j, hwc i] at h1
    have h2 : g * (w N1 i * c j) = g * (w N1 j * c i) := by linear_combination h1
    exact mul_left_cancel₀ hgne h2
  have hlamc : ∀ j, w N1 j = lam * c j := by
    intro j
    have h0 := hprop 0 j
    have h1 := hprop 1 j
    have h2 := hprop 2 j
    rw [hlam]
    linear_combination (-(w N1 j)) * hbez - x0 * h0 - x1 * h1 - x2 * h2
  have hlam0 : lam ≠ 0 := by
    intro h0
    apply wne N1 hN0N1 le_rfl
    funext j
    rw [hlamc j, h0, zero_mul]; rfl
  have hcne : ∀ i, c i ≠ 0 := by
    intro i h0
    exact hz i (by rw [hwc i, h0, mul_zero])
  -- the three powers at `N1` divide `lam * (c 0 * c 1 * c 2)`
  have hdvd : ∀ i, Q p N1 i ∣ lam * c i := by
    intro i
    rw [← hlamc i]
    exact dvd_mul_left _ _
  -- the theorem of Evertse for `c 0 + c 1 + c 2 = 0`
  have hcsum : c 0 + c 1 + c 2 = 0 := by
    have hrel := (hr N0 le_rfl hN0N1).2.1
    have e : w N0 0 + w N0 1 + w N0 2 = 0 := hrel
    rw [hwc 0, hwc 1, hwc 2] at e
    have : g * (c 0 + c 1 + c 2) = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left hgne
  have hcgcd : Finset.univ.gcd c = 1 := by
    have h1 : ∀ i, Finset.univ.gcd c ∣ c i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
    have h2 : Finset.univ.gcd c ∣ 1 := by
      rw [← hbez]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left (h1 0) _) (dvd_mul_of_dvd_left (h1 1) _))
        (dvd_mul_of_dvd_left (h1 2) _)
    exact Int.eq_one_of_dvd_one (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd) h2
  have hcpart : ∀ t : Finset (Fin 3), t.Nonempty → t ≠ Finset.univ → ∑ i ∈ t, c i ≠ 0 := by
    intro t ht htu h0
    have hsum3 : ∑ i, c i = 0 := by rw [Fin.sum_univ_three]; exact hcsum
    have hcompl : ∑ i ∈ tᶜ, c i = 0 := by
      have := Finset.sum_add_sum_compl t c
      rw [h0, zero_add, hsum3] at this
      exact this
    have hcard : t.card = 1 ∨ tᶜ.card = 1 := by
      have h1 := ht.card_pos
      have h2 : t.card < 3 := by
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 htu)
        simpa using this
      have h3 := Finset.card_compl t
      simp only [Fintype.card_fin] at h3
      omega
    rcases hcard with h | h
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h
      rw [hi, Finset.sum_singleton] at h0
      exact hcne i h0
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h
      rw [hi, Finset.sum_singleton] at hcompl
      exact hcne i hcompl
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => |c i|) Finset.univ_nonempty
  set C : ℝ := |(c k : ℝ)| with hCdef
  have hC1 : 1 ≤ C := by
    rw [hCdef]; exact_mod_cast Int.one_le_abs (hcne k)
  have hC0 : 0 < C := by linarith
  have hCmax : ∀ i, |(c i : ℝ)| ≤ C := by
    intro i
    have := hk i (Finset.mem_univ i)
    rw [hCdef]; exact_mod_cast this
  have hEvk := hEv 3 le_rfl c (by rw [Fin.sum_univ_three]; exact hcsum) hcgcd hcpart k
  rw [← hCdef] at hEvk
  -- the common divisors with the powers at `N1`
  set gi : Fin 3 → ℕ := fun i => Int.gcd (Q p N1 i) (c i) with hgi
  have hgipos : ∀ i, 0 < gi i := fun i => Int.gcd_pos_of_ne_zero_right _ (hcne i)
  have hnu : ∀ i, (primePart (∏ i, p i) (c i) : ℝ) * (gi i : ℝ) ≤ C := by
    intro i
    have hdc : gi i ∣ (c i).natAbs := by
      exact Int.natCast_dvd.1 (Int.gcd_dvd_right _ _)
    have hdQ : gi i ∣ p i ^ Nat.log (p i) N1 := by
      have h1 : (gi i : ℤ) ∣ Q p N1 i := Int.gcd_dvd_left _ _
      unfold Q at h1
      exact_mod_cast h1
    have hcpos : 0 < (c i).natAbs := Int.natAbs_pos.2 (hcne i)
    have h2 : primePart (∏ i, p i) (c i) ≤ (c i).natAbs / gi i := by
      refine primePart_le (Nat.div_pos (Nat.le_of_dvd hcpos hdc) (hgipos i)) fun m hm hmN => ?_
      have h3 : Nat.Coprime m (gi i) := by
        have : Nat.Coprime m (p i) :=
          Nat.Coprime.coprime_dvd_right (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) hmN
        exact Nat.Coprime.coprime_dvd_right hdQ (this.pow_right _)
      refine (Nat.dvd_div_iff_mul_dvd hdc).2 ?_
      rw [mul_comm]
      exact h3.mul_dvd_of_dvd_of_dvd hm hdc
    have h4 : primePart (∏ i, p i) (c i) * gi i ≤ (c i).natAbs :=
      le_trans (Nat.mul_le_mul_right _ h2) (Nat.div_mul_le_self _ _)
    have h5 : ((c i).natAbs : ℝ) = |(c i : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    refine le_trans ?_ (hCmax i)
    rw [← h5]
    exact_mod_cast h4
  have hgprod : κ * C ^ d * ((gi 0 : ℝ) * (gi 1 : ℝ) * (gi 2 : ℝ)) ≤ C * C * C := by
    rw [Fin.prod_univ_three] at hEvk
    have h1 := mul_le_mul_of_nonneg_right hEvk
      (show (0 : ℝ) ≤ (gi 0 : ℝ) * (gi 1 : ℝ) * (gi 2 : ℝ) by positivity)
    refine le_trans h1 ?_
    have e : (primePart (∏ i, p i) (c 0) : ℝ) * (primePart (∏ i, p i) (c 1) : ℝ)
          * (primePart (∏ i, p i) (c 2) : ℝ) * ((gi 0 : ℝ) * (gi 1 : ℝ) * (gi 2 : ℝ))
        = ((primePart (∏ i, p i) (c 0) : ℝ) * (gi 0 : ℝ))
          * ((primePart (∏ i, p i) (c 1) : ℝ) * (gi 1 : ℝ))
          * ((primePart (∏ i, p i) (c 2) : ℝ) * (gi 2 : ℝ)) := by ring
    rw [e]
    exact mul_le_mul (mul_le_mul (hnu 0) (hnu 1) (by positivity) hC0.le) (hnu 2) (by positivity)
      (mul_nonneg hC0.le hC0.le)
  -- the three powers divide `lam * (g 0 * g 1 * g 2)`
  have hdvdg : ∀ i, Q p N1 i ∣ lam * (gi i : ℤ) := by
    intro i
    have h1 : Q p N1 i ∣ lam * Q p N1 i := dvd_mul_left _ _
    have h2 : Q p N1 i ∣ lam * c i := hdvd i
    have h3 := Int.dvd_coe_gcd h1 h2
    rw [Int.gcd_mul_left] at h3
    push_cast at h3
    have h4 : Q p N1 i ∣ |lam| * (gi i : ℤ) := h3
    rcases abs_choice lam with h | h
    · rwa [h] at h4
    · rw [h, neg_mul, dvd_neg] at h4; exact h4
  set Pi : ℤ := lam * ((gi 0 : ℤ) * (gi 1 : ℤ) * (gi 2 : ℤ)) with hPi
  have d0 : Q p N1 0 ∣ Pi := by
    have e : Pi = (lam * (gi 0 : ℤ)) * ((gi 1 : ℤ) * (gi 2 : ℤ)) := by rw [hPi]; ring
    rw [e]; exact dvd_mul_of_dvd_left (hdvdg 0) _
  have d1 : Q p N1 1 ∣ Pi := by
    have e : Pi = (lam * (gi 1 : ℤ)) * ((gi 0 : ℤ) * (gi 2 : ℤ)) := by rw [hPi]; ring
    rw [e]; exact dvd_mul_of_dvd_left (hdvdg 1) _
  have d2 : Q p N1 2 ∣ Pi := by
    have e : Pi = (lam * (gi 2 : ℤ)) * ((gi 0 : ℤ) * (gi 1 : ℤ)) := by rw [hPi]; ring
    rw [e]; exact dvd_mul_of_dvd_left (hdvdg 2) _
  have dall : Q p N1 0 * Q p N1 1 * Q p N1 2 ∣ Pi := by
    refine IsCoprime.mul_dvd ?_ ?_ d2
    · exact IsCoprime.mul_left (Q_coprime hco N1 (show (0 : Fin 3) ≠ 2 by decide))
        (Q_coprime hco N1 (show (1 : Fin 3) ≠ 2 by decide))
    · exact (Q_coprime hco N1 (show (0 : Fin 3) ≠ 1 by decide)).mul_dvd d0 d1
  have hPine : Pi ≠ 0 := by
    refine mul_ne_zero hlam0 (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
    · exact_mod_cast (hgipos 0).ne'
    · exact_mod_cast (hgipos 1).ne'
    · exact_mod_cast (hgipos 2).ne'
  have hupper : (Q p N1 0 : ℝ) * (Q p N1 1 : ℝ) * (Q p N1 2 : ℝ)
      ≤ |(lam : ℝ)| * ((gi 0 : ℝ) * (gi 1 : ℝ) * (gi 2 : ℝ)) := by
    have hleZ : Q p N1 0 * Q p N1 1 * Q p N1 2 ≤ |Pi| :=
      Int.le_of_dvd (abs_pos.mpr hPine) ((dvd_abs _ _).mpr dall)
    have h1 : (Q p N1 0 : ℝ) * (Q p N1 1 : ℝ) * (Q p N1 2 : ℝ) ≤ |(Pi : ℝ)| := by
      exact_mod_cast hleZ
    have h2 : |(Pi : ℝ)| = |(lam : ℝ)| * ((gi 0 : ℝ) * (gi 1 : ℝ) * (gi 2 : ℝ)) := by
      rw [hPi]; push_cast; rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, Nat.abs_cast]
    rwa [h2] at h1
  -- sizes
  have hlamC : |(lam : ℝ)| * C ≤ a * Real.exp (B1 / 2) * Real.exp B1 := by
    have h1 : |(w N1 k : ℝ)| = |(lam : ℝ)| * C := by
      rw [hlamc k, Int.cast_mul, abs_mul]
    have hb := (hr N1 hN0N1 le_rfl).2.2 k
    have hQle : |(Q p N1 k : ℝ)| ≤ Real.exp B1 := by
      have hQpos : (0 : ℝ) < (Q p N1 k : ℝ) := by exact_mod_cast Q_pos hp N1 k
      rw [abs_of_pos hQpos]
      have h2 : p k ^ Nat.log (p k) N1 ≤ N1 := Nat.pow_log_le_self _ (by omega)
      have h3 : (Q p N1 k : ℝ) ≤ N1 := by unfold Q; exact_mod_cast h2
      exact le_trans h3 hN1le
    have hexp : Real.exp (h N1 / 2) ≤ Real.exp (B1 / 2) :=
      Real.exp_le_exp.mpr (by linarith [hle N1 (le_trans hN01 hN0N1) le_rfl])
    rw [← h1]
    have e : (w N1 k : ℝ) = (r N1 k : ℝ) * (Q p N1 k : ℝ) := by simp [w]
    rw [e, abs_mul]
    exact mul_le_mul (le_trans hb (mul_le_mul_of_nonneg_left hexp ha)) hQle (abs_nonneg _)
      (mul_nonneg ha (Real.exp_pos _).le)
  have hCle : C ≤ a * Real.exp (A / 2) * Real.exp A := by
    have h1 : C ≤ |(w N0 k : ℝ)| := by
      rw [hwc k, Int.cast_mul, abs_mul]
      refine le_mul_of_one_le_left hC0.le ?_
      have : (1 : ℤ) ≤ g := hgpos
      have h2 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast this
      exact le_trans h2 (le_abs_self _)
    have hb := (hr N0 le_rfl hN0N1).2.2 k
    rw [hgt0] at hb
    have hQle : |(Q p N0 k : ℝ)| ≤ Real.exp A := by
      have hQpos : (0 : ℝ) < (Q p N0 k : ℝ) := by exact_mod_cast Q_pos hp N0 k
      rw [abs_of_pos hQpos]
      have h2 : p k ^ Nat.log (p k) N0 ≤ N0 := Nat.pow_log_le_self _ (by omega)
      have h3 : (Q p N0 k : ℝ) ≤ N0 := by unfold Q; exact_mod_cast h2
      exact le_trans h3 hN0le
    have e : (w N0 k : ℝ) = (r N0 k : ℝ) * (Q p N0 k : ℝ) := by simp [w]
    rw [e, abs_mul] at h1
    exact le_trans h1 (mul_le_mul hb hQle (abs_nonneg _) (mul_nonneg ha (Real.exp_pos _).le))
  have ha1 : a ≤ 1 := by
    have h1 : (2 : ℝ) ≤ Pm := by exact_mod_cast hPm2
    have h2 : (1 : ℝ) ≤ 2 * (Pm : ℝ) ^ 2 := by nlinarith
    have h3 : a ^ 2 ≤ 2 * (Pm : ℝ) ^ 2 * a ^ 2 := le_mul_of_one_le_left (sq_nonneg a) h2
    nlinarith
  have hCexp : C ≤ Real.exp (3 * A / 2) := by
    have e : Real.exp (3 * A / 2) = Real.exp (A / 2) * Real.exp A := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    refine le_trans hCle ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) ha1
  have hlamexp : |(lam : ℝ)| * C ≤ Real.exp (3 * B1 / 2) := by
    have e : Real.exp (3 * B1 / 2) = Real.exp (B1 / 2) * Real.exp B1 := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    refine le_trans hlamC ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) ha1
  have hlow : ∀ i, Real.exp B1 < (Q p N1 i : ℝ) * Pm := by
    intro i
    have h1 : Real.exp B1 < (N1 : ℝ) + 1 := by rw [hN1def]; exact Nat.lt_floor_add_one _
    have h2 : (N1 : ℤ) + 1 ≤ Q p N1 i * Pm := by
      have := N_lt_Q hp hP N1 i
      omega
    have h3 : (N1 : ℝ) + 1 ≤ (Q p N1 i : ℝ) * Pm := by exact_mod_cast h2
    linarith
  have hprodlow : Real.exp (3 * B1)
      < ((Q p N1 0 : ℝ) * Pm) * ((Q p N1 1 : ℝ) * Pm) * ((Q p N1 2 : ℝ) * Pm) := by
    have e : Real.exp (3 * B1) = Real.exp B1 * Real.exp B1 * Real.exp B1 := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [e]
    have h01 := mul_lt_mul'' (hlow 0) (hlow 1) (Real.exp_pos _).le (Real.exp_pos _).le
    exact mul_lt_mul'' h01 (hlow 2) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (Real.exp_pos _).le
  -- `exp (3 B1) < K * (|lam| C) * C ^ (2 - d)`
  have hrp : C * C * C = C ^ d * (C * C ^ (2 - d)) := by
    have e1 : C ^ d * (C * C ^ (2 - d)) = C * (C ^ d * C ^ (2 - d)) := by ring
    have e2 : C ^ d * C ^ (2 - d) = C ^ (2 : ℕ) := by
      rw [← Real.rpow_add hC0, ← Real.rpow_natCast C 2]
      congr 1
      push_cast
      ring
    rw [e1, e2]; ring
  have hg3 : κ * ((gi 0 : ℝ) * (gi 1 : ℝ) * (gi 2 : ℝ)) ≤ C * C ^ (2 - d) := by
    have hCd : 0 < C ^ d := Real.rpow_pos_of_pos hC0 _
    refine le_of_mul_le_mul_left ?_ hCd
    calc C ^ d * (κ * ((gi 0 : ℝ) * (gi 1 : ℝ) * (gi 2 : ℝ)))
        = κ * C ^ d * ((gi 0 : ℝ) * (gi 1 : ℝ) * (gi 2 : ℝ)) := by ring
      _ ≤ C * C * C := hgprod
      _ = C ^ d * (C * C ^ (2 - d)) := hrp
  have h2d : 0 ≤ 2 - d := by linarith
  have hCrp : C ^ (2 - d) ≤ Real.exp (3 * A / 2 * (2 - d)) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow hC0.le hCexp h2d
  have hfinal : Real.exp (3 * B1)
      < K * (Real.exp (3 * B1 / 2) * Real.exp (3 * A / 2 * (2 - d))) := by
    have h1 : ((Q p N1 0 : ℝ) * Pm) * ((Q p N1 1 : ℝ) * Pm) * ((Q p N1 2 : ℝ) * Pm)
        = ((Q p N1 0 : ℝ) * (Q p N1 1 : ℝ) * (Q p N1 2 : ℝ)) * (Pm : ℝ) ^ 3 := by ring
    have h2 : ((Q p N1 0 : ℝ) * (Q p N1 1 : ℝ) * (Q p N1 2 : ℝ)) * κ
        ≤ (|(lam : ℝ)| * C) * C ^ (2 - d) := by
      calc ((Q p N1 0 : ℝ) * (Q p N1 1 : ℝ) * (Q p N1 2 : ℝ)) * κ
          ≤ (|(lam : ℝ)| * ((gi 0 : ℝ) * (gi 1 : ℝ) * (gi 2 : ℝ))) * κ :=
            mul_le_mul_of_nonneg_right hupper hκ.le
        _ = |(lam : ℝ)| * (κ * ((gi 0 : ℝ) * (gi 1 : ℝ) * (gi 2 : ℝ))) := by ring
        _ ≤ |(lam : ℝ)| * (C * C ^ (2 - d)) := mul_le_mul_of_nonneg_left hg3 (abs_nonneg _)
        _ = (|(lam : ℝ)| * C) * C ^ (2 - d) := by ring
    have h3 : (|(lam : ℝ)| * C) * C ^ (2 - d)
        ≤ Real.exp (3 * B1 / 2) * Real.exp (3 * A / 2 * (2 - d)) :=
      mul_le_mul hlamexp hCrp (Real.rpow_nonneg hC0.le _) (Real.exp_pos _).le
    have h4 : (Q p N1 0 : ℝ) * (Q p N1 1 : ℝ) * (Q p N1 2 : ℝ)
        ≤ (Real.exp (3 * B1 / 2) * Real.exp (3 * A / 2 * (2 - d))) / κ :=
      (le_div_iff₀ hκ).2 (le_trans h2 h3)
    have h5 := mul_le_mul_of_nonneg_right h4 (pow_nonneg hPmR.le 3)
    have e : (Real.exp (3 * B1 / 2) * Real.exp (3 * A / 2 * (2 - d))) / κ * (Pm : ℝ) ^ 3
        = K * (Real.exp (3 * B1 / 2) * Real.exp (3 * A / 2 * (2 - d))) := by rw [hK]; ring
    rw [e] at h5
    rw [h1] at hprodlow
    exact lt_of_lt_of_le hprodlow h5
  have hlogs : 3 * B1 < Real.log K + (3 * B1 / 2 + 3 * A / 2 * (2 - d)) := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hfinal
    rwa [Real.log_exp, Real.log_mul hK0.ne' (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne',
      Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h1
  have e : 3 * B1 - (3 * B1 / 2 + 3 * A / 2 * (2 - d)) = 3 / 2 * (A * θ - A * (μ / 2)) := by
    rw [hB1def, hd]; ring
  have h6 : A * (μ / 2) ≤ A * (θ / 2) := mul_le_mul_of_nonneg_left (by linarith) hA
  linarith

end TwoPrimesGapsBlock
