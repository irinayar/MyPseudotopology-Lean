import LeanCheck.TwoPrimesDigits

/-!
# TwoPrimes: digit changes in two coprime bases, beyond the golden ratio

`golden_marks` of `TwoPrimesDigits` gives the effective lower bound `log n / log γ` for the number of digit
changes (or non-zero digits) of an irrational number in two coprime bases.  Here `γ` is replaced by a smaller
number `lam`.  One theorem on linear forms in logarithms is a **hypothesis**:

* `Matveev`: E. M. Matveev's theorem for three logarithms of positive rationals, in the form quoted as
  Theorem 3.1 of M. Mignotte and P. Voutier, *A kit for linear forms in three logarithms*
  (arXiv:2205.08899), where the size of the coefficients is measured against the first height.

The bound for two logarithms of coprime integers which is also needed (`BakerTwo`, a case of a theorem of
A. Baker) is derived from it (`bakerTwo_of_matveev`).

The theorems are `beyond_golden`, and `beyond_golden_DC`, `beyond_golden_NZ`.
-/

namespace TwoPrimesBeyondGolden

open Finset Real TwoPrimesDigits

/-! ## The two cited theorems -/

/-- The logarithmic height of a rational number. -/
noncomputable def height (r : ℚ) : ℝ := log (max r.num.natAbs r.den : ℕ)

/-- Matveev's theorem for three logarithms of positive rationals. -/
def Matveev : Prop :=
  ∃ C1 : ℝ, 0 < C1 ∧ ∀ (α : Fin 3 → ℚ) (b : Fin 3 → ℤ) (A : Fin 3 → ℝ) (B : ℝ),
    (∀ j, 0 < α j) →
    (∀ x : Fin 3 → ℤ, ∑ j, (x j : ℝ) * log (α j) = 0 → x = 0) →
    b 0 ≠ 0 → (∀ j, 0 < A j) → (∀ j, height (α j) ≤ A j) → (∀ j, |log (α j)| ≤ A j) →
    (∀ j, |(b j : ℝ)| * A j / A 0 ≤ B) →
    -(C1 * A 0 * A 1 * A 2 * log (1.5 * exp 1 * B)) < log |∑ j, (b j : ℝ) * log (α j)|

/-- Baker's theorem for the logarithms of two fixed coprime integers. -/
def BakerTwo (b c : ℕ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ x y : ℤ, ¬(x = 0 ∧ y = 0) →
    (exp 1 * max |(x : ℝ)| |(y : ℝ)|) ^ (-κ) ≤ |(x : ℝ) * log c + (y : ℝ) * log b|

lemma bakerTwo_symm {b c : ℕ} (h : BakerTwo b c) : BakerTwo c b := by
  obtain ⟨κ, hκ, h⟩ := h
  refine ⟨κ, hκ, fun x y hxy => ?_⟩
  have := h y x (fun hh => hxy ⟨hh.2, hh.1⟩)
  rwa [max_comm, add_comm] at this

/-! ## Elementary inequalities -/

lemma log_le_two_sqrt {y : ℝ} (hy : 0 < y) : log y ≤ 2 * sqrt y := by
  have h1 := log_le_sub_one_of_pos (sqrt_pos.2 hy)
  rw [log_sqrt hy.le] at h1
  linarith

/-- `x log (M / x)` increases as long as `x ≤ M / e`. -/
lemma xlog_mono {x y Z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ Z) :
    x * log (1.5 * exp 1 * Z / x) ≤ y * log (1.5 * exp 1 * Z / y) := by
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have hZ : 0 < Z := lt_of_lt_of_le hy0 hy
  set M := 1.5 * exp 1 * Z with hM
  have hM0 : 0 < M := by positivity
  have h1 : 1 ≤ log (M / y) := by
    rw [le_log_iff_exp_le (div_pos hM0 hy0), le_div_iff₀ hy0, hM]
    have := mul_le_mul_of_nonneg_left hy (exp_pos 1).le
    nlinarith [exp_pos 1]
  have h2 : x * (log y - log x) ≤ y - x := by
    have h3 := log_le_sub_one_of_pos (div_pos hy0 hx)
    rw [log_div hy0.ne' hx.ne'] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hx.le
    have e : x * (y / x - 1) = y - x := by field_simp
    linarith
  have e1 : log (M / x) = log (M / y) + (log y - log x) := by
    rw [log_div hM0.ne' hx.ne', log_div hM0.ne' hy0.ne']; ring
  rw [e1]
  have h5 : y - x ≤ (y - x) * log (M / y) := le_mul_of_one_le_right (by linarith) h1
  nlinarith

lemma abs_log_le_two {u : ℝ} (hu : |u - 1| ≤ 1 / 4) : |log u| ≤ 2 * |u - 1| := by
  have h := abs_le.1 hu
  have hu0 : 0 < u := by linarith
  have h1 := log_le_sub_one_of_pos hu0
  have h2 := log_le_sub_one_of_pos (inv_pos.2 hu0)
  rw [log_inv] at h2
  have h3 : u⁻¹ - 1 ≤ 2 * |u - 1| := by
    have e : u⁻¹ - 1 = (1 - u) / u := by field_simp
    rw [e, div_le_iff₀ hu0, abs_sub_comm]
    have h4 := le_abs_self (1 - u)
    nlinarith [abs_nonneg (1 - u)]
  have h5 := le_abs_self (u - 1)
  rw [abs_le]; constructor <;> nlinarith [abs_nonneg (u - 1)]

lemma padicValNat_le_log {r n : ℕ} (hr : r.Prime) (hn : n ≠ 0) :
    (padicValNat r n : ℝ) * log 2 ≤ log n := by
  have h1 : r ^ padicValNat r n ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) pow_padicValNat_dvd
  have h2 : (2 : ℝ) ^ padicValNat r n ≤ n := by
    have : 2 ^ padicValNat r n ≤ n := le_trans (Nat.pow_le_pow_left hr.two_le _) h1
    exact_mod_cast this
  have h3 := log_le_log (by positivity) h2
  rwa [log_pow] at h3

lemma abs_padicValRat_le {r : ℕ} (hr : r.Prime) {N f : ℤ} (hN : N ≠ 0) (hf : f ≠ 0) {M : ℝ}
    (hNM : log N.natAbs ≤ M) (hfM : log f.natAbs ≤ M) :
    |(padicValRat r ((N : ℚ) / f) : ℝ)| * log 2 ≤ M := by
  haveI : Fact r.Prime := ⟨hr⟩
  rw [padicValRat.div (by exact_mod_cast hN) (by exact_mod_cast hf), padicValRat.of_int,
    padicValRat.of_int]
  have hl : (0 : ℝ) ≤ log 2 := log_nonneg (by norm_num)
  have a1 := padicValNat_le_log hr (Int.natAbs_ne_zero.2 hN)
  have a2 := padicValNat_le_log hr (Int.natAbs_ne_zero.2 hf)
  have e1 : (padicValInt r N : ℝ) = (padicValNat r N.natAbs : ℝ) := rfl
  have e2 : (padicValInt r f : ℝ) = (padicValNat r f.natAbs : ℝ) := rfl
  push_cast
  rw [e1, e2]
  have h0 : (0 : ℝ) ≤ (padicValNat r N.natAbs : ℝ) := Nat.cast_nonneg _
  have h0' : (0 : ℝ) ≤ (padicValNat r f.natAbs : ℝ) := Nat.cast_nonneg _
  rcases le_total (padicValNat r f.natAbs : ℝ) (padicValNat r N.natAbs : ℝ) with h | h
  · rw [abs_of_nonneg (by linarith)]
    nlinarith
  · rw [abs_of_nonpos (by linarith)]
    nlinarith

/-! ## Baker's bound for two logarithms follows from Matveev's theorem -/

lemma independent_three (b c t : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c) (hco : Nat.Coprime b c) (ht : t.Prime)
    (htb : ¬ t ∣ b) (htc : ¬ t ∣ c) (x : Fin 3 → ℤ)
    (h : ∑ j, (x j : ℝ) * log ((![(c : ℚ), (b : ℚ), (t : ℚ)] j : ℚ) : ℝ) = 0) : x = 0 := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht.pos
  have hrel : (x 0 : ℝ) * log c + (x 1 : ℝ) * log b + (x 2 : ℝ) * log t = 0 := by
    rw [Fin.sum_univ_three] at h
    have h' : (x 0 : ℝ) * log (((c : ℚ)) : ℝ) + (x 1 : ℝ) * log (((b : ℚ)) : ℝ)
        + (x 2 : ℝ) * log (((t : ℚ)) : ℝ) = 0 := h
    simpa using h'
  have hQ : (c : ℚ) ^ (x 0) * (b : ℚ) ^ (x 1) * (t : ℚ) ^ (x 2) = 1 := by
    have hR : (c : ℝ) ^ (x 0) * (b : ℝ) ^ (x 1) * (t : ℝ) ^ (x 2) = 1 := by
      have h1 : ∀ (y : ℝ), 0 < y → ∀ n : ℤ, y ^ n = exp ((n : ℝ) * log y) := by
        intro y hy n
        rw [← log_zpow, exp_log (zpow_pos hy _)]
      rw [h1 _ hc0, h1 _ hb0, h1 _ ht0, ← exp_add, ← exp_add, hrel, exp_zero]
    refine Rat.cast_injective (α := ℝ) ?_
    push_cast
    exact hR
  have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have htQ : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne_zero
  have hval : ∀ (s : ℕ) [Fact s.Prime], x 0 * (padicValNat s c : ℤ) + x 1 * (padicValNat s b : ℤ)
      + x 2 * (padicValNat s t : ℤ) = 0 := by
    intro s _
    have h1 := congrArg (padicValRat s) hQ
    rw [padicValRat.mul (mul_ne_zero (zpow_ne_zero _ hcQ) (zpow_ne_zero _ hbQ))
        (zpow_ne_zero _ htQ),
      padicValRat.mul (zpow_ne_zero _ hcQ) (zpow_ne_zero _ hbQ),
      padicValRat.zpow, padicValRat.zpow, padicValRat.zpow, padicValRat.of_nat,
      padicValRat.of_nat, padicValRat.of_nat, padicValRat.one] at h1
    exact h1
  obtain ⟨r, hr, hrc⟩ := Nat.exists_prime_and_dvd (show c ≠ 1 by omega)
  obtain ⟨r', hr', hrb⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  haveI : Fact r.Prime := ⟨hr⟩
  haveI : Fact r'.Prime := ⟨hr'⟩
  haveI : Fact t.Prime := ⟨ht⟩
  have hrnb : ¬ r ∣ b := fun h => hr.ne_one (Nat.dvd_one.1 (hco ▸ Nat.dvd_gcd h hrc))
  have hr'nc : ¬ r' ∣ c := fun h => hr'.ne_one (Nat.dvd_one.1 (hco ▸ Nat.dvd_gcd hrb h))
  have hrt : ¬ r ∣ t := fun h => by
    rcases (Nat.dvd_prime ht).1 h with h1 | h1
    · exact hr.ne_one h1
    · exact htc (h1 ▸ hrc)
  have hr't : ¬ r' ∣ t := fun h => by
    rcases (Nat.dvd_prime ht).1 h with h1 | h1
    · exact hr'.ne_one h1
    · exact htb (h1 ▸ hrb)
  have h0 : x 0 = 0 := by
    have h1 := hval r
    rw [padicValNat.eq_zero_of_not_dvd hrnb, padicValNat.eq_zero_of_not_dvd hrt] at h1
    simp only [Nat.cast_zero, mul_zero, add_zero] at h1
    have : 1 ≤ padicValNat r c := one_le_padicValNat_of_dvd (by omega) hrc
    exact (mul_eq_zero.1 h1).resolve_right (by omega)
  have h1 : x 1 = 0 := by
    have h1 := hval r'
    rw [padicValNat.eq_zero_of_not_dvd hr'nc, padicValNat.eq_zero_of_not_dvd hr't] at h1
    simp only [Nat.cast_zero, mul_zero, add_zero, zero_add] at h1
    have : 1 ≤ padicValNat r' b := one_le_padicValNat_of_dvd (by omega) hrb
    exact (mul_eq_zero.1 h1).resolve_right (by omega)
  have h2 : x 2 = 0 := by
    have h2' := hval t
    rw [h0, h1, zero_mul, zero_mul, zero_add, zero_add, padicValNat_self] at h2'
    simpa using h2'
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

lemma height_natCast {n : ℕ} (hn : 2 ≤ n) : height (n : ℚ) = log n := by
  unfold height
  rw [Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, max_eq_left (by omega : 1 ≤ n)]

/-- Baker's bound for the logarithms of two coprime integers, from Matveev's theorem with a third prime. -/
theorem bakerTwo_of_matveev (hM : Matveev) (b c : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hco : Nat.Coprime b c) : BakerTwo b c := by
  obtain ⟨C1, hC1, hMat⟩ := hM
  obtain ⟨t, htge, ht⟩ := Nat.exists_infinite_primes (b * c + 1)
  have hbc : 0 < b * c := Nat.mul_pos (by omega) (by omega)
  have htb : ¬ t ∣ b := fun h => by
    have h1 := Nat.le_of_dvd (by omega) h
    have h2 : b ≤ b * c := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have htc : ¬ t ∣ c := fun h => by
    have h1 := Nat.le_of_dvd (by omega) h
    have h2 : c ≤ b * c := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hcR : (1 : ℝ) < c := by exact_mod_cast (show 1 < c by omega)
  have htR : (1 : ℝ) < t := by exact_mod_cast ht.one_lt
  set LB := log (b : ℝ) with hLB
  set LC := log (c : ℝ) with hLC
  set LT := log (t : ℝ) with hLT
  have hLB0 : 0 < LB := log_pos hbR
  have hLC0 : 0 < LC := log_pos hcR
  have hLT0 : 0 < LT := log_pos htR
  set R : ℝ := max 1 (LB / LC) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have h15R : 0 ≤ log (1.5 * R) := log_nonneg (by linarith)
  set κ : ℝ := max 1 (C1 * LC * LB * LT * (1 + log (1.5 * R))) with hκ
  have hκ1 : 1 ≤ κ := le_max_left _ _
  refine ⟨κ, by linarith, fun x y hxy => ?_⟩
  set H : ℝ := max |(x : ℝ)| |(y : ℝ)| with hH
  have hH1 : 1 ≤ H := by
    rcases eq_or_ne x 0 with h | h
    · have hy : y ≠ 0 := fun h' => hxy ⟨h, h'⟩
      exact le_trans (by exact_mod_cast Int.one_le_abs hy) (le_max_right _ _)
    · exact le_trans (by exact_mod_cast Int.one_le_abs h) (le_max_left _ _)
  have he : 1 ≤ exp 1 := by
    have := add_one_le_exp (1 : ℝ); linarith
  have heH : exp 1 ≤ exp 1 * H := le_mul_of_one_le_right (exp_pos 1).le hH1
  have heH0 : 0 < exp 1 * H := lt_of_lt_of_le (exp_pos 1) heH
  have hlogeH : 1 ≤ log (exp 1 * H) := by
    have := log_le_log (exp_pos 1) heH
    rwa [log_exp] at this
  rcases eq_or_ne x 0 with hx | hx
  · have hy : y ≠ 0 := fun h' => hxy ⟨hx, h'⟩
    have h1 : (exp 1 * H) ^ (-κ) ≤ exp (-1) := by
      rw [rpow_def_of_pos heH0]
      refine exp_le_exp.mpr ?_
      have := mul_le_mul hlogeH hκ1 zero_le_one (by linarith : 0 ≤ log (exp 1 * H))
      linarith
    have h2 : exp (-1) ≤ log 2 := by
      have a1 : exp (-1) < 0.3678794412 := exp_neg_one_lt_d9
      have a2 : (0.6931471803 : ℝ) < log 2 := log_two_gt_d9
      linarith
    have h3 : log 2 ≤ |(x : ℝ) * LC + (y : ℝ) * LB| := by
      rw [hx, Int.cast_zero, zero_mul, zero_add, abs_mul, abs_of_pos hLB0]
      have a1 : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast Int.one_le_abs hy
      have a2 : log 2 ≤ LB := log_le_log two_pos (by exact_mod_cast hb)
      exact le_trans a2 (le_mul_of_one_le_left hLB0.le a1)
    exact le_trans h1 (le_trans h2 h3)
  · set B : ℝ := R * H with hBdef
    have hxR : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hx
    have hkey := hMat ![(c : ℚ), (b : ℚ), (t : ℚ)] ![x, y, 0] ![LC, LB, LT] B
      (by
        intro j
        fin_cases j
        · show (0 : ℚ) < (c : ℚ)
          exact_mod_cast (show 0 < c by omega)
        · show (0 : ℚ) < (b : ℚ)
          exact_mod_cast (show 0 < b by omega)
        · show (0 : ℚ) < (t : ℚ)
          exact_mod_cast ht.pos)
      (fun z hz => independent_three b c t hb hc hco ht htb htc z hz)
      (by show x ≠ 0; exact hx)
      (by
        intro j
        fin_cases j
        · exact hLC0
        · exact hLB0
        · exact hLT0)
      (by
        intro j
        fin_cases j
        · show height (c : ℚ) ≤ LC
          rw [height_natCast hc]
        · show height (b : ℚ) ≤ LB
          rw [height_natCast hb]
        · show height (t : ℚ) ≤ LT
          rw [height_natCast ht.two_le])
      (by
        intro j
        fin_cases j
        · show |log (((c : ℚ)) : ℝ)| ≤ LC
          rw [Rat.cast_natCast, abs_of_pos hLC0]
        · show |log (((b : ℚ)) : ℝ)| ≤ LB
          rw [Rat.cast_natCast, abs_of_pos hLB0]
        · show |log (((t : ℚ)) : ℝ)| ≤ LT
          rw [Rat.cast_natCast, abs_of_pos hLT0])
      (by
        intro j
        fin_cases j
        · show |(x : ℝ)| * LC / LC ≤ B
          rw [mul_div_assoc, div_self hLC0.ne', mul_one, hBdef]
          exact le_trans (le_max_left _ _) (le_mul_of_one_le_left (by linarith) hR1)
        · show |(y : ℝ)| * LB / LC ≤ B
          rw [mul_div_assoc, hBdef, mul_comm R]
          exact mul_le_mul (le_max_right _ _) (le_max_right _ _)
            (div_nonneg hLB0.le hLC0.le) (by linarith)
        · show |((0 : ℤ) : ℝ)| * LT / LC ≤ B
          rw [Int.cast_zero, abs_zero, zero_mul, zero_div, hBdef]
          exact mul_nonneg (by linarith) (by linarith))
    have hsum : ∑ j, ((![x, y, 0] j : ℤ) : ℝ) * log ((![(c : ℚ), (b : ℚ), (t : ℚ)] j : ℚ) : ℝ)
        = (x : ℝ) * LC + (y : ℝ) * LB := by
      rw [Fin.sum_univ_three]
      show (x : ℝ) * log (((c : ℚ)) : ℝ) + (y : ℝ) * log (((b : ℚ)) : ℝ)
        + ((0 : ℤ) : ℝ) * log (((t : ℚ)) : ℝ) = (x : ℝ) * LC + (y : ℝ) * LB
      rw [hLC, hLB]
      push_cast
      ring
    rw [hsum] at hkey
    have hkey' : -(C1 * LC * LB * LT * log (1.5 * exp 1 * B))
        < log |(x : ℝ) * LC + (y : ℝ) * LB| := hkey
    have hΛ0 : (x : ℝ) * LC + (y : ℝ) * LB ≠ 0 := by
      intro h0
      have := independent_three b c t hb hc hco ht htb htc ![x, y, 0] (by rw [hsum]; exact h0)
      exact hx (congrFun this 0)
    have hlogB : log (1.5 * exp 1 * B) ≤ log (exp 1 * H) * (1 + log (1.5 * R)) := by
      have e : 1.5 * exp 1 * B = (exp 1 * H) * (1.5 * R) := by rw [hBdef]; ring
      rw [e, log_mul heH0.ne' (by positivity : (1.5 : ℝ) * R ≠ 0)]
      have := le_mul_of_one_le_left h15R hlogeH
      linarith
    have hbound : C1 * LC * LB * LT * log (1.5 * exp 1 * B) ≤ κ * log (exp 1 * H) := by
      have h1 := mul_le_mul_of_nonneg_left hlogB
        (show 0 ≤ C1 * LC * LB * LT by positivity)
      have h2 : C1 * LC * LB * LT * (1 + log (1.5 * R)) ≤ κ := le_max_right _ _
      have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ log (exp 1 * H))
      have e : C1 * LC * LB * LT * (log (exp 1 * H) * (1 + log (1.5 * R)))
          = C1 * LC * LB * LT * (1 + log (1.5 * R)) * log (exp 1 * H) := by ring
      linarith
    rw [rpow_def_of_pos heH0]
    have h4 : log (exp 1 * H) * -κ ≤ log |(x : ℝ) * LC + (y : ℝ) * LB| := by
      have e : log (exp 1 * H) * -κ = -(κ * log (exp 1 * H)) := by ring
      linarith
    have h5 := exp_le_exp.mpr h4
    rwa [exp_log (abs_pos.2 hΛ0)] at h5

/-! ## Two consecutive small integers are impossible -/

set_option maxHeartbeats 1000000 in
-- one long argument with the two cited theorems
/-- If `N c^a - f b^m = -N'` with `f` bounded, then `N`, `N'` cannot both be small against `b^m`. -/
lemma no_two_small (hM : Matveev) (b c : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c) (hco : Nat.Coprime b c)
    (hB : BakerTwo b c) (K : ℝ) (hK : 1 ≤ K) :
    ∃ ε Z : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ ∀ (N N' f : ℤ) (a m : ℕ), N ≠ 0 → N' ≠ 0 → f ≠ 0 →
      N * (c : ℤ) ^ a - f * (b : ℤ) ^ m = -N' → |(f : ℝ)| ≤ K →
      |(N : ℝ)| ≤ exp (ε * ((m : ℝ) * log b) + K) →
      |(N' : ℝ)| ≤ exp (ε * ((m : ℝ) * log b) + K) →
      (a : ℝ) * log c ≤ (m : ℝ) * log b + K → (m : ℝ) * log b < Z := by
  obtain ⟨C1, hC1, hMat⟩ := hM
  obtain ⟨κ, hκ, hBak⟩ := hB
  have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hcR : (1 : ℝ) < c := by exact_mod_cast (show 1 < c by omega)
  have hb0 : (0 : ℝ) < b := by linarith
  have hc0 : (0 : ℝ) < c := by linarith
  set LB := log (b : ℝ) with hLB
  set LC := log (c : ℝ) with hLC
  have hLB0 : 0 < LB := log_pos hbR
  have hLC0 : 0 < LC := log_pos hcR
  have h2 : (0 : ℝ) < log 2 := log_pos one_lt_two
  set C2 : ℝ := C1 * LC * LB with hC2
  have hC20 : 0 < C2 := by positivity
  set ε : ℝ := min (1 / 8) (1 / (96 * exp 1 * C2 ^ 2)) with hε
  have hden : (0 : ℝ) < 96 * exp 1 * C2 ^ 2 := by positivity
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos one_pos hden)
  have hε8 : ε ≤ 1 / 8 := min_le_left _ _
  set W : ℝ := log (1.5 * exp 1 / ε) with hW
  have hW0 : 0 ≤ W := by
    refine log_nonneg ?_
    rw [le_div_iff₀ hε0]
    have := add_one_le_exp (1 : ℝ)
    nlinarith
  have hsmall : C2 * (ε * W) ≤ 1 / 4 := by
    have h1 : W ≤ 2 * sqrt (1.5 * exp 1 / ε) := log_le_two_sqrt (by positivity)
    have h2' : ε * sqrt (1.5 * exp 1 / ε) = sqrt (1.5 * exp 1 * ε) := by
      have e : 1.5 * exp 1 * ε = ε ^ 2 * (1.5 * exp 1 / ε) := by field_simp
      rw [e, sqrt_mul (sq_nonneg _), sqrt_sq hε0.le]
    have h3 : sqrt (1.5 * exp 1 * ε) ≤ 1 / (8 * C2) := by
      rw [sqrt_le_left (by positivity)]
      have h4 : ε ≤ 1 / (96 * exp 1 * C2 ^ 2) := min_le_right _ _
      have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 1.5 * exp 1 by positivity)
      have e : 1.5 * exp 1 * (1 / (96 * exp 1 * C2 ^ 2)) = (1 / (8 * C2)) ^ 2 := by
        have := (exp_pos 1).ne'
        field_simp
        ring
      rwa [e] at h5
    have h6 : ε * W ≤ 2 * sqrt (1.5 * exp 1 * ε) := by
      have := mul_le_mul_of_nonneg_left h1 hε0.le
      rw [← h2']
      linarith
    have h7 : ε * W ≤ 2 * (1 / (8 * C2)) := le_trans h6 (by linarith)
    have h8 := mul_le_mul_of_nonneg_left h7 hC20.le
    have e : C2 * (2 * (1 / (8 * C2))) = 1 / 4 := by field_simp; ring
    linarith
  set K' : ℝ := K + log K + 1 with hK'
  have hlogK : 0 ≤ log K := log_nonneg hK
  have hlogKle : log K ≤ K := le_trans (log_le_sub_one_of_pos (by linarith)) (by linarith)
  have hK'1 : 1 ≤ K' := by rw [hK']; linarith
  -- the primes used when the logarithms are dependent
  obtain ⟨r, hr, hrc⟩ := Nat.exists_prime_and_dvd (show c ≠ 1 by omega)
  obtain ⟨r', hr', hrb⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  haveI : Fact r.Prime := ⟨hr⟩
  haveI : Fact r'.Prime := ⟨hr'⟩
  have hrnb : ¬ r ∣ b := fun h => hr.ne_one (Nat.dvd_one.1 (hco ▸ Nat.dvd_gcd h hrc))
  have hr'nc : ¬ r' ∣ c := fun h => hr'.ne_one (Nat.dvd_one.1 (hco ▸ Nat.dvd_gcd hrb h))
  set vc : ℕ := padicValNat r c with hvc
  set vb : ℕ := padicValNat r' b with hvb
  have hvc1 : 1 ≤ vc := one_le_padicValNat_of_dvd (by omega) hrc
  have hvb1 : 1 ≤ vb := one_le_padicValNat_of_dvd (by omega) hrb
  set D : ℝ := (vb + vc) / log 2 + (vc * vb : ℝ) * (1 / LC + 1 / LB) + 1 with hD
  have hD1 : 1 ≤ D := by
    have h1 : 0 ≤ ((vb : ℝ) + vc) / log 2 := div_nonneg (by positivity) h2.le
    have h3 : 0 ≤ (vc * vb : ℝ) * (1 / LC + 1 / LB) := by positivity
    rw [hD]; linarith
  have hD0 : 0 < D := by linarith
  set c_dep : ℝ := log (2 * (vc * vb : ℝ)) + K with hcdep
  set Z : ℝ := max (max (2 * (K + log 4)) K') (max (2 * (log 2 + K + C2 * K' * W) + 1)
    (max (4 * |c_dep|) ((4 * κ) ^ 2 * (2 * exp 1 * D)) + 1)) with hZ
  refine ⟨ε, Z, hε0, hε8, fun N N' f a m hN hN' hf hid hfK hNs hN's haz => ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  set z : ℝ := (m : ℝ) * LB with hz
  have hZle : Z ≤ z := hcon
  rw [hZ, max_le_iff, max_le_iff, max_le_iff] at hZle
  obtain ⟨⟨hz1, hzK'⟩, hz2, hzdep⟩ := hZle
  have hz0 : 0 < z := lt_of_lt_of_le (by linarith) hzK'
  have hlog4 : 0 < log 4 := log_pos (by norm_num)
  have hbm : ((b : ℝ)) ^ m = exp z := by
    rw [hz, hLB, ← log_pow, exp_log (pow_pos hb0 _)]
  have hidR : (N : ℝ) * (c : ℝ) ^ a - (f : ℝ) * (b : ℝ) ^ m = -(N' : ℝ) := by exact_mod_cast hid
  have hfR : (1 : ℝ) ≤ |(f : ℝ)| := by exact_mod_cast Int.one_le_abs hf
  have hNR : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs hN
  have hsmallexp : exp (ε * z + K) < exp z := by
    refine exp_lt_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_right hε8 hz0.le
    linarith
  -- `N` and `f` have the same sign
  have hsign : (0 : ℚ) < (N : ℚ) / f := by
    by_contra h
    rw [not_lt] at h
    have h1 : (N : ℝ) / f ≤ 0 := by exact_mod_cast h
    have hfr : (f : ℝ) ≠ 0 := by exact_mod_cast hf
    have h3 : (N : ℝ) * f ≤ 0 := by
      have e : (N : ℝ) * f = (N / f) * (f : ℝ) ^ 2 := by field_simp
      rw [e]
      exact mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)
    have h4 : |(f : ℝ)| * (b : ℝ) ^ m ≤ |(N' : ℝ)| := by
      have e : (N' : ℝ) = (f : ℝ) * (b : ℝ) ^ m - (N : ℝ) * (c : ℝ) ^ a := by linarith
      have hP : (0 : ℝ) ≤ (b : ℝ) ^ m := by positivity
      have hQ : (0 : ℝ) ≤ (c : ℝ) ^ a := by positivity
      rcases le_total 0 (f : ℝ) with hf0 | hf0
      · have hf1 : 0 < (f : ℝ) := lt_of_le_of_ne hf0 (Ne.symm hfr)
        have hN0 : (N : ℝ) ≤ 0 := nonpos_of_mul_nonpos_left h3 hf1
        rw [abs_of_nonneg hf0, e]
        refine le_trans ?_ (le_abs_self _)
        have := mul_nonpos_of_nonpos_of_nonneg hN0 hQ
        linarith
      · have hf1 : (f : ℝ) < 0 := lt_of_le_of_ne hf0 hfr
        have hN0 : 0 ≤ (N : ℝ) := by
          by_contra hh
          rw [not_le] at hh
          exact absurd h3 (not_le.2 (mul_pos_of_neg_of_neg hh hf1))
        rw [abs_of_nonpos hf0, e]
        refine le_trans ?_ (neg_le_abs _)
        have := mul_nonneg hN0 hQ
        linarith
    have h5 : (b : ℝ) ^ m ≤ |(f : ℝ)| * (b : ℝ) ^ m := le_mul_of_one_le_left (by positivity) hfR
    have := le_trans (le_trans h5 h4) hN's
    rw [hbm] at this
    exact absurd (lt_of_le_of_lt this hsmallexp) (lt_irrefl _)
  set α1 : ℚ := (N : ℚ) / f with hα1
  have hα1R : (0 : ℝ) < (α1 : ℝ) := by exact_mod_cast hsign
  set Λ : ℝ := log α1 + (a : ℝ) * LC - (m : ℝ) * LB with hΛ
  have hbm0 : (0 : ℝ) < (b : ℝ) ^ m := pow_pos hb0 _
  have hfr : (f : ℝ) ≠ 0 := by exact_mod_cast hf
  have hexpΛ : exp Λ - 1 = -(N' : ℝ) / ((f : ℝ) * (b : ℝ) ^ m) := by
    have h1 : exp Λ = (α1 : ℝ) * (c : ℝ) ^ a / (b : ℝ) ^ m := by
      rw [hΛ, exp_sub, exp_add, exp_log hα1R, ← hz, ← hbm, hLC, ← log_pow,
        exp_log (pow_pos hc0 _)]
    have h3 : (α1 : ℝ) = (N : ℝ) / f := by rw [hα1]; push_cast; ring
    rw [h1, h3, ← hidR]
    field_simp
  have habs : |exp Λ - 1| ≤ exp (K - (1 - ε) * z) := by
    have hfb : (b : ℝ) ^ m ≤ |(f : ℝ)| * (b : ℝ) ^ m := le_mul_of_one_le_left hbm0.le hfR
    rw [hexpΛ, abs_div, abs_neg, abs_mul, abs_of_pos hbm0, div_le_iff₀ (by positivity)]
    refine le_trans hN's ?_
    have e : exp (ε * z + K) = exp (K - (1 - ε) * z) * (b : ℝ) ^ m := by
      rw [hbm, ← exp_add]; congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hfb (exp_pos _).le
  have hquarter : |exp Λ - 1| ≤ 1 / 4 := by
    refine le_trans habs ?_
    have h1 : K - (1 - ε) * z ≤ -log 4 := by
      have := mul_le_mul_of_nonneg_right hε8 hz0.le
      linarith
    refine le_trans (exp_le_exp.mpr h1) ?_
    rw [exp_neg, exp_log (by norm_num : (0 : ℝ) < 4)]
    norm_num
  have hΛle : |Λ| ≤ 2 * exp (K - (1 - ε) * z) := by
    have h1 := abs_log_le_two hquarter
    rw [log_exp] at h1
    linarith
  have hΛ0 : Λ ≠ 0 := by
    intro h
    rw [h, exp_zero, sub_self] at hexpΛ
    have : -(N' : ℝ) = 0 := by
      have := (div_eq_zero_iff.1 hexpΛ.symm).resolve_right (mul_ne_zero hfr hbm0.ne')
      exact this
    exact hN' (by exact_mod_cast neg_eq_zero.1 this)
  have hΛpos : 0 < |Λ| := abs_pos.2 hΛ0
  have hlogΛ : log |Λ| ≤ log 2 + (K - (1 - ε) * z) := by
    have := log_le_log hΛpos hΛle
    rwa [log_mul two_ne_zero (exp_pos _).ne', log_exp] at this
  -- sizes of the numerator and the denominator
  have hNnat : log (N.natAbs : ℝ) ≤ ε * z + K := by
    have h1 : (N.natAbs : ℝ) = |(N : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h1]
    have := log_le_log (by linarith) hNs
    rwa [log_exp] at this
  have hfnat : log (f.natAbs : ℝ) ≤ log K := by
    have h1 : (f.natAbs : ℝ) = |(f : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h1]
    exact log_le_log (by linarith) hfK
  set M : ℝ := ε * z + K + log K with hMdef
  have hεz : 0 ≤ ε * z := (mul_pos hε0 hz0).le
  have hNM : log (N.natAbs : ℝ) ≤ M := le_trans hNnat (by linarith)
  have hfM : log (f.natAbs : ℝ) ≤ M := le_trans hfnat (by linarith)
  have hMK' : M + 1 = ε * z + K' := by rw [hMdef, hK']; ring
  have hεK' : ε * z + K' ≤ z + K' := by
    have := mul_le_mul_of_nonneg_right hε8 hz0.le
    linarith
  have haz' : (a : ℝ) * LC ≤ z + K' := le_trans haz (by rw [hK']; linarith)
  by_cases hind : ∀ x : Fin 3 → ℤ,
      ∑ j, (x j : ℝ) * log ((![α1, (c : ℚ), (b : ℚ)] j : ℚ) : ℝ) = 0 → x = 0
  · -- independent logarithms: Matveev
    set A1 : ℝ := max (log (max N.natAbs f.natAbs : ℕ)) 1 with hA1
    have hA11 : 1 ≤ A1 := le_max_right _ _
    have hA10 : 0 < A1 := by linarith
    have hNf : (1 : ℝ) ≤ (max N.natAbs f.natAbs : ℕ) := by
      have : 1 ≤ max N.natAbs f.natAbs :=
        le_trans (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 hN)) (le_max_left _ _)
      exact_mod_cast this
    have hlogmax : log (max N.natAbs f.natAbs : ℕ) ≤ M := by
      rcases le_total N.natAbs f.natAbs with h | h
      · rw [max_eq_right h]; exact hfM
      · rw [max_eq_left h]; exact hNM
    have hA1le : A1 ≤ ε * z + K' := by
      rw [← hMK']
      have hM0 : 0 ≤ M := le_trans (log_nonneg hNf) hlogmax
      exact max_le (by linarith) (by linarith)
    set B : ℝ := (z + K') / A1 with hBdef
    have hh1 : height α1 ≤ A1 := by
      refine le_trans ?_ (le_max_left _ _)
      unfold height
      have h1 : α1.num.natAbs ≤ N.natAbs := by
        have : α1.num ∣ N := by
          rw [hα1, ← Rat.divInt_eq_div]; exact Rat.num_dvd N hf
        exact Nat.le_of_dvd (Int.natAbs_pos.2 hN) (Int.natAbs_dvd_natAbs.2 this)
      have h3 : α1.den ≤ f.natAbs := by
        have : (α1.den : ℤ) ∣ f := by
          rw [hα1, ← Rat.divInt_eq_div]; exact Rat.den_dvd N f
        exact Nat.le_of_dvd (Int.natAbs_pos.2 hf) (Int.natCast_dvd.1 this)
      have h4 : max α1.num.natAbs α1.den ≤ max N.natAbs f.natAbs := max_le_max h1 h3
      have h5 : 0 < max α1.num.natAbs α1.den := lt_of_lt_of_le α1.den_pos (le_max_right _ _)
      exact log_le_log (by exact_mod_cast h5) (by exact_mod_cast h4)
    have hl1 : |log (α1 : ℝ)| ≤ A1 := by
      refine le_trans ?_ (le_max_left _ _)
      have h1 : (α1 : ℝ) = |(N : ℝ)| / |(f : ℝ)| := by
        rw [← abs_div, ← abs_of_pos hα1R, hα1]
        push_cast; ring_nf
      rw [h1, log_div (by linarith : |(N : ℝ)| ≠ 0) (by linarith : |(f : ℝ)| ≠ 0)]
      have e1 : (N.natAbs : ℝ) = |(N : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      have e2 : (f.natAbs : ℝ) = |(f : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      have a1 : log |(N : ℝ)| ≤ log (max N.natAbs f.natAbs : ℕ) := by
        rw [← e1]
        exact log_le_log (by rw [e1]; linarith) (by exact_mod_cast le_max_left _ _)
      have a2 : log |(f : ℝ)| ≤ log (max N.natAbs f.natAbs : ℕ) := by
        rw [← e2]
        exact log_le_log (by rw [e2]; linarith) (by exact_mod_cast le_max_right _ _)
      have a3 := log_nonneg hNR
      have a4 := log_nonneg hfR
      rw [abs_le]; constructor <;> linarith
    have hheight : ∀ n : ℕ, 2 ≤ n → height (n : ℚ) = log n := by
      intro n hn
      unfold height
      rw [Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, max_eq_left (by omega : 1 ≤ n)]
    have hAB : A1 ≤ z + K' := le_trans hA1le hεK'
    have hkey := hMat ![α1, (c : ℚ), (b : ℚ)] ![1, (a : ℤ), -(m : ℤ)] ![A1, LC, LB] B
      (by
        intro j
        fin_cases j
        · exact hsign
        · show (0 : ℚ) < (c : ℚ)
          exact_mod_cast (show 0 < c by omega)
        · show (0 : ℚ) < (b : ℚ)
          exact_mod_cast (show 0 < b by omega))
      hind (by show (1 : ℤ) ≠ 0; exact one_ne_zero)
      (by
        intro j
        fin_cases j
        · exact hA10
        · exact hLC0
        · exact hLB0)
      (by
        intro j
        fin_cases j
        · exact hh1
        · show height (c : ℚ) ≤ LC
          rw [hheight c hc]
        · show height (b : ℚ) ≤ LB
          rw [hheight b hb])
      (by
        intro j
        fin_cases j
        · exact hl1
        · show |log (((c : ℚ)) : ℝ)| ≤ LC
          rw [Rat.cast_natCast, abs_of_pos hLC0]
        · show |log (((b : ℚ)) : ℝ)| ≤ LB
          rw [Rat.cast_natCast, abs_of_pos hLB0])
      (by
        intro j
        fin_cases j
        · show |((1 : ℤ) : ℝ)| * A1 / A1 ≤ B
          rw [Int.cast_one, abs_one, one_mul, div_self hA10.ne', hBdef, le_div_iff₀ hA10, one_mul]
          exact hAB
        · show |(((a : ℤ)) : ℝ)| * LC / A1 ≤ B
          rw [Int.cast_natCast, Nat.abs_cast, hBdef]
          exact div_le_div_of_nonneg_right haz' hA10.le
        · show |((-(m : ℤ) : ℤ) : ℝ)| * LB / A1 ≤ B
          rw [Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast, ← hz, hBdef]
          exact div_le_div_of_nonneg_right (by linarith) hA10.le)
    have hsum : ∑ j, ((![1, (a : ℤ), -(m : ℤ)] j : ℤ) : ℝ)
        * log ((![α1, (c : ℚ), (b : ℚ)] j : ℚ) : ℝ) = Λ := by
      rw [Fin.sum_univ_three]
      show ((1 : ℤ) : ℝ) * log (α1 : ℝ) + (((a : ℤ)) : ℝ) * log (((c : ℚ)) : ℝ)
        + ((-(m : ℤ) : ℤ) : ℝ) * log (((b : ℚ)) : ℝ) = Λ
      rw [hΛ, hLC, hLB]
      push_cast
      ring
    rw [hsum] at hkey
    have hkey' : -(C1 * A1 * LC * LB * log (1.5 * exp 1 * B)) < log |Λ| := hkey
    have hmono : A1 * log (1.5 * exp 1 * B) ≤ (ε * z + K') * W := by
      have h1 := xlog_mono hA10 hA1le hεK'
      have e : 1.5 * exp 1 * B = 1.5 * exp 1 * (z + K') / A1 := by rw [hBdef]; ring
      rw [e]
      refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (le_trans hA10.le hA1le))
      have hy0 : 0 < ε * z + K' := lt_of_lt_of_le hA10 hA1le
      refine log_le_log (div_pos (mul_pos (by positivity) (by linarith)) hy0) ?_
      rw [div_le_div_iff₀ hy0 hε0]
      have h2' : (z + K') * ε ≤ ε * z + K' := by
        have h3 : ε * K' ≤ 1 * K' := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        linarith
      have h4 := mul_le_mul_of_nonneg_left h2' (show (0 : ℝ) ≤ 1.5 * exp 1 by positivity)
      linarith
    have h1 : C1 * A1 * LC * LB * log (1.5 * exp 1 * B) ≤ C2 * ((ε * z + K') * W) := by
      have e : C1 * A1 * LC * LB * log (1.5 * exp 1 * B) = C2 * (A1 * log (1.5 * exp 1 * B)) := by
        rw [hC2]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hmono hC20.le
    have h3 : C2 * ((ε * z + K') * W) = (C2 * (ε * W)) * z + C2 * K' * W := by ring
    have h4 := mul_le_mul_of_nonneg_right hsmall hz0.le
    have h5 := mul_le_mul_of_nonneg_right hε8 hz0.le
    linarith
  · -- dependent logarithms: Baker
    push Not at hind
    obtain ⟨x, hx, hx0⟩ := hind
    have hrel : (x 0 : ℝ) * log (α1 : ℝ) + (x 1 : ℝ) * LC + (x 2 : ℝ) * LB = 0 := by
      rw [Fin.sum_univ_three] at hx
      have hx' : (x 0 : ℝ) * log (α1 : ℝ) + (x 1 : ℝ) * log (((c : ℚ)) : ℝ)
          + (x 2 : ℝ) * log (((b : ℚ)) : ℝ) = 0 := hx
      simpa [hLC, hLB] using hx'
    -- the relation as an identity of rational numbers
    have hQ : α1 ^ (x 0) * (c : ℚ) ^ (x 1) * (b : ℚ) ^ (x 2) = 1 := by
      have hR : (α1 : ℝ) ^ (x 0) * (c : ℝ) ^ (x 1) * (b : ℝ) ^ (x 2) = 1 := by
        have h1 : ∀ (y : ℝ), 0 < y → ∀ n : ℤ, y ^ n = exp ((n : ℝ) * log y) := by
          intro y hy n
          rw [← log_zpow, exp_log (zpow_pos hy _)]
        rw [h1 _ hα1R, h1 _ hc0, h1 _ hb0, ← exp_add, ← exp_add, ← hLC, ← hLB, hrel, exp_zero]
      refine Rat.cast_injective (α := ℝ) ?_
      push_cast
      exact hR
    have hα10 : α1 ≠ 0 := hsign.ne'
    have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
    have hval : ∀ (s : ℕ) [Fact s.Prime],
        x 0 * padicValRat s α1 + x 1 * (padicValNat s c : ℤ) + x 2 * (padicValNat s b : ℤ) = 0 := by
      intro s _
      have h1 := congrArg (padicValRat s) hQ
      rw [padicValRat.mul (mul_ne_zero (zpow_ne_zero _ hα10) (zpow_ne_zero _ hcQ))
          (zpow_ne_zero _ hbQ),
        padicValRat.mul (zpow_ne_zero _ hα10) (zpow_ne_zero _ hcQ),
        padicValRat.zpow, padicValRat.zpow, padicValRat.zpow, padicValRat.of_nat,
        padicValRat.of_nat, padicValRat.one] at h1
      exact h1
    have hvr : x 0 * padicValRat r α1 + x 1 * (vc : ℤ) = 0 := by
      have h1 := hval r
      rw [padicValNat.eq_zero_of_not_dvd hrnb] at h1
      simpa [hvc] using h1
    have hvr' : x 0 * padicValRat r' α1 + x 2 * (vb : ℤ) = 0 := by
      have h1 := hval r'
      rw [padicValNat.eq_zero_of_not_dvd hr'nc] at h1
      simpa [hvb] using h1
    have hx00 : x 0 ≠ 0 := by
      intro h
      rw [h, zero_mul, zero_add] at hvr hvr'
      have h1 : x 1 = 0 := (mul_eq_zero.1 hvr).resolve_right (by omega)
      have h3 : x 2 = 0 := (mul_eq_zero.1 hvr').resolve_right (by omega)
      apply hx0
      funext j
      fin_cases j
      · exact h
      · exact h1
      · exact h3
    set u : ℤ := padicValRat r α1 * vb with hu
    set v : ℤ := padicValRat r' α1 * vc with hv
    set k0 : ℤ := (vc : ℤ) * vb with hk0
    have hk0pos : 0 < k0 := by rw [hk0]; exact mul_pos (by omega) (by omega)
    have hk0R : (0 : ℝ) < (k0 : ℝ) := by exact_mod_cast hk0pos
    have hklog : (k0 : ℝ) * log (α1 : ℝ) = (u : ℝ) * LC + (v : ℝ) * LB := by
      have e1 : (x 0 : ℝ) * (padicValRat r α1 : ℝ) = -((x 1 : ℝ) * vc) := by
        have := congrArg (fun n : ℤ => (n : ℝ)) hvr
        push_cast at this
        linarith
      have e2 : (x 0 : ℝ) * (padicValRat r' α1 : ℝ) = -((x 2 : ℝ) * vb) := by
        have := congrArg (fun n : ℤ => (n : ℝ)) hvr'
        push_cast at this
        linarith
      have h1 : (x 0 : ℝ) * ((k0 : ℝ) * log (α1 : ℝ) - ((u : ℝ) * LC + (v : ℝ) * LB)) = 0 := by
        rw [hk0, hu, hv]
        push_cast
        linear_combination ((vc : ℝ) * vb) * hrel - (vb : ℝ) * LC * e1 - (vc : ℝ) * LB * e2
      have hx0R : (x 0 : ℝ) ≠ 0 := by exact_mod_cast hx00
      have := (mul_eq_zero.1 h1).resolve_left hx0R
      linarith
    set X : ℤ := u + k0 * a with hX
    set Y : ℤ := v - k0 * m with hY
    have hXY : (X : ℝ) * LC + (Y : ℝ) * LB = (k0 : ℝ) * Λ := by
      rw [hX, hY, hΛ]
      push_cast
      linear_combination -hklog
    have hXY0 : ¬(X = 0 ∧ Y = 0) := by
      rintro ⟨h1, h3⟩
      rw [h1, h3] at hXY
      simp only [Int.cast_zero, zero_mul, add_zero] at hXY
      exact (mul_ne_zero hk0R.ne' hΛ0) hXY.symm
    have hlow := hBak X Y hXY0
    -- the coefficients are at most a constant times `z + K'`
    have hzK : 0 < z + K' := by linarith
    have hMz : M ≤ z + K' := by linarith
    have habsv : ∀ (s : ℕ), s.Prime → |(padicValRat s α1 : ℝ)| ≤ (z + K') / log 2 := by
      intro s hs
      rw [le_div_iff₀ h2]
      exact le_trans (abs_padicValRat_le hs hN hf hNM hfM) hMz
    have hmz : (m : ℝ) = z / LB := by rw [hz]; field_simp
    have haz2 : (a : ℝ) ≤ (z + K') / LC := by
      rw [le_div_iff₀ hLC0]; exact haz'
    have hk0cast : (k0 : ℝ) = (vc : ℝ) * vb := by rw [hk0]; push_cast; ring
    have hXb : |(X : ℝ)| ≤ D * (z + K') := by
      have e : (X : ℝ) = (padicValRat r α1 : ℝ) * vb + ((vc : ℝ) * vb) * a := by
        rw [hX, hu, hk0]; push_cast; ring
      rw [e]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, Nat.abs_cast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (vc : ℝ) * vb * a)]
      have h1 := mul_le_mul_of_nonneg_right (habsv r hr) (Nat.cast_nonneg (α := ℝ) vb)
      have h3 := mul_le_mul_of_nonneg_left haz2 (show (0 : ℝ) ≤ (vc : ℝ) * vb by positivity)
      have h4 : (z + K') / log 2 * vb + (vc : ℝ) * vb * ((z + K') / LC)
          = ((vb : ℝ) / log 2 + (vc : ℝ) * vb * (1 / LC)) * (z + K') := by ring
      have h5 : (vb : ℝ) / log 2 + (vc : ℝ) * vb * (1 / LC) ≤ D := by
        rw [hD, add_div, mul_add]
        have a1 : (0 : ℝ) ≤ (vc : ℝ) / log 2 := div_nonneg (Nat.cast_nonneg _) h2.le
        have a2 : (0 : ℝ) ≤ (vc : ℝ) * vb * (1 / LB) := by positivity
        linarith
      have h6 := mul_le_mul_of_nonneg_right h5 hzK.le
      linarith
    have hYb : |(Y : ℝ)| ≤ D * (z + K') := by
      have e : (Y : ℝ) = (padicValRat r' α1 : ℝ) * vc - ((vc : ℝ) * vb) * m := by
        rw [hY, hv, hk0]; push_cast; ring
      rw [e]
      refine le_trans (abs_sub _ _) ?_
      rw [abs_mul, Nat.abs_cast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (vc : ℝ) * vb * m)]
      have h1 := mul_le_mul_of_nonneg_right (habsv r' hr') (Nat.cast_nonneg (α := ℝ) vc)
      have hm' : (m : ℝ) ≤ (z + K') / LB := by
        rw [hmz]; exact div_le_div_of_nonneg_right (by linarith) hLB0.le
      have h3 := mul_le_mul_of_nonneg_left hm' (show (0 : ℝ) ≤ (vc : ℝ) * vb by positivity)
      have h4 : (z + K') / log 2 * vc + (vc : ℝ) * vb * ((z + K') / LB)
          = ((vc : ℝ) / log 2 + (vc : ℝ) * vb * (1 / LB)) * (z + K') := by ring
      have h5 : (vc : ℝ) / log 2 + (vc : ℝ) * vb * (1 / LB) ≤ D := by
        rw [hD, add_div, mul_add]
        have a1 : (0 : ℝ) ≤ (vb : ℝ) / log 2 := div_nonneg (Nat.cast_nonneg _) h2.le
        have a2 : (0 : ℝ) ≤ (vc : ℝ) * vb * (1 / LC) := by positivity
        linarith
      have h6 := mul_le_mul_of_nonneg_right h5 hzK.le
      linarith
    set Q : ℝ := exp 1 * max |(X : ℝ)| |(Y : ℝ)| with hQdef
    have hmax1 : (1 : ℝ) ≤ max |(X : ℝ)| |(Y : ℝ)| := by
      rcases eq_or_ne X 0 with h | h
      · have hY' : Y ≠ 0 := fun h' => hXY0 ⟨h, h'⟩
        exact le_trans (by exact_mod_cast Int.one_le_abs hY') (le_max_right _ _)
      · exact le_trans (by exact_mod_cast Int.one_le_abs h) (le_max_left _ _)
    have hQ0 : 0 < Q := mul_pos (exp_pos 1) (by linarith)
    have hQle : Q ≤ exp 1 * D * (2 * z) := by
      have h1 : max |(X : ℝ)| |(Y : ℝ)| ≤ D * (2 * z) := by
        refine le_trans (max_le hXb hYb) (mul_le_mul_of_nonneg_left (by linarith) hD0.le)
      have := mul_le_mul_of_nonneg_left h1 (exp_pos 1).le
      rw [hQdef]; linarith
    have hup : |(X : ℝ) * LC + (Y : ℝ) * LB| ≤ (k0 : ℝ) * (2 * exp (K - (1 - ε) * z)) := by
      rw [hXY, abs_mul, abs_of_pos hk0R]
      exact mul_le_mul_of_nonneg_left hΛle hk0R.le
    have hchain := le_trans hlow hup
    have hlogs : -κ * log Q ≤ log (2 * (k0 : ℝ)) + (K - (1 - ε) * z) := by
      have h1 := log_le_log (rpow_pos_of_pos hQ0 _) hchain
      rw [log_rpow hQ0] at h1
      have e : (k0 : ℝ) * (2 * exp (K - (1 - ε) * z))
          = (2 * (k0 : ℝ)) * exp (K - (1 - ε) * z) := by ring
      rw [e, log_mul (mul_pos two_pos hk0R).ne' (exp_pos _).ne', log_exp] at h1
      exact h1
    have hcd : log (2 * (k0 : ℝ)) + K = c_dep := by rw [hcdep, hk0cast]
    set T : ℝ := exp 1 * D * (2 * z) with hT
    have hT0 : 0 < T := lt_of_lt_of_le hQ0 hQle
    have hlogQ : log Q ≤ 2 * sqrt T := le_trans (log_le_log hQ0 hQle) (log_le_two_sqrt hT0)
    have hsq : (4 * κ) * sqrt (2 * exp 1 * D) ≤ sqrt z := by
      have h1 : (4 * κ) ^ 2 * (2 * exp 1 * D) ≤ z := by
        have := le_max_right (4 * |c_dep|) ((4 * κ) ^ 2 * (2 * exp 1 * D))
        linarith
      have h3 := sqrt_le_sqrt h1
      rwa [sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)] at h3
    have hsT : sqrt T = sqrt (2 * exp 1 * D) * sqrt z := by
      have e : T = (2 * exp 1 * D) * z := by rw [hT]; ring
      rw [e, sqrt_mul (by positivity)]
    have h3 : κ * log Q ≤ z / 2 := by
      have h4 := mul_le_mul_of_nonneg_left hlogQ hκ.le
      have h5 := mul_le_mul_of_nonneg_right hsq (sqrt_nonneg z)
      rw [mul_self_sqrt hz0.le] at h5
      have h6 : κ * (2 * sqrt T) = ((4 * κ) * sqrt (2 * exp 1 * D) * sqrt z) / 2 := by
        rw [hsT]; ring
      linarith
    have h7 : c_dep ≤ z / 4 - 1 / 4 := by
      have a1 := le_max_left (4 * |c_dep|) ((4 * κ) ^ 2 * (2 * exp 1 * D))
      have a2 := le_abs_self c_dep
      linarith
    have h8 := mul_le_mul_of_nonneg_right hε8 hz0.le
    linarith

/-! ## Growth: the golden bound cannot be sharp twice in a row -/

/-- With `w i = z (i+1) + z i / γ`, three steps lose at least `ε z (j+2)`. -/
lemma three_steps (z z' : ℕ → ℝ) (b : ℕ → Bool) (c0 ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 8)
    (hc0 : 0 ≤ c0) (J : ℕ) (hz : ∀ i, 0 ≤ z i)
    (hz' : ∀ i, J ≤ i → z' (i + 1) ≤ z i) (hz'' : ∀ i, J ≤ i → z' i ≤ z i)
    (hsame : ∀ i, J ≤ i → b (i + 1) = b i → z' (i + 1) = z' i)
    (hdiff : ∀ i, J ≤ i → b (i + 1) ≠ b i → z' (i + 1) = z i)
    (hgold : ∀ i, J ≤ i → z (i + 1) ≤ z i + z' i + c0)
    (htwice : ∀ i, J ≤ i → b (i + 1) ≠ b i →
      ε * z i < z i + z' i - z (i + 1) ∨ ε * z i < z (i + 1) + z' (i + 1) - z (i + 2))
    (j : ℕ) (hj : J ≤ j) :
    z (j + 4) + z (j + 3) / goldenRatio
      ≤ goldenRatio ^ 3 * (z (j + 1) + z j / goldenRatio)
        + (goldenRatio ^ 2 + goldenRatio + 1) * c0 - ε * z (j + 2) := by
  set γ := goldenRatio with hγ
  have hγ1 : 1 < γ := one_lt_goldenRatio
  have hγ0 : 0 < γ := goldenRatio_pos
  have hsq : γ ^ 2 = γ + 1 := goldenRatio_sq
  set w : ℕ → ℝ := fun i => z (i + 1) + z i / γ with hw
  set L : ℕ → ℝ := fun h => z (h + 1) + z h + c0 - z (h + 2) with hL
  -- `w (h+1) = γ w h + c0 - L h`
  have step : ∀ h, w (h + 1) = γ * w h + c0 - L h := by
    intro h
    simp only [hw, hL]
    have e1 : γ * (z (h + 1) + z h / γ) = γ * z (h + 1) + z h := by field_simp
    have e2 : z (h + 1) / γ = (γ - 1) * z (h + 1) := by
      rw [div_eq_iff hγ0.ne']
      linear_combination (-(z (h + 1))) * hsq
    have e3 : h + 1 + 1 = h + 2 := rfl
    rw [e1, e3, e2]; ring
  have Lnonneg : ∀ h, J ≤ h → 0 ≤ L h := by
    intro h hh
    have h1 := hgold (h + 1) (by omega)
    have h3 := hz' h hh
    simp only [hL]
    linarith
  have hbig : ε * z (j + 2) ≤ L j ∨ ε * z (j + 2) ≤ L (j + 1) ∨ ε * z (j + 2) ≤ L (j + 2) := by
    by_cases hb : b (j + 3) = b (j + 2)
    swap
    · rcases htwice (j + 2) (by omega) hb with h | h
      · right; left
        have h3 := hz' (j + 1) (by omega)
        simp only [hL]
        change ε * z (j + 2) ≤ z (j + 2) + z (j + 1) + c0 - z (j + 3)
        have : z' (j + 2) ≤ z (j + 1) := h3
        have h' : ε * z (j + 2) < z (j + 2) + z' (j + 2) - z (j + 3) := h
        linarith
      · right; right
        have h3 : z' (j + 3) = z (j + 2) := hdiff (j + 2) (by omega) hb
        change ε * z (j + 2) ≤ z (j + 3) + z (j + 2) + c0 - z (j + 4)
        have h' : ε * z (j + 2) < z (j + 3) + z' (j + 3) - z (j + 4) := h
        linarith
    · have h3 : z' (j + 3) = z' (j + 2) := hsame (j + 2) (by omega) hb
      have h4 : z' (j + 2) ≤ z (j + 1) := hz' (j + 1) (by omega)
      have h5 : z (j + 4) ≤ z (j + 3) + z' (j + 3) + c0 := hgold (j + 3) (by omega)
      by_cases hcl : z (j + 1) ≤ 3 / 4 * z (j + 2)
      · right; right
        change ε * z (j + 2) ≤ z (j + 3) + z (j + 2) + c0 - z (j + 4)
        have h6 := mul_le_mul_of_nonneg_right hε (hz (j + 2))
        have h7 := hz (j + 2)
        linarith
      · left
        rw [not_le] at hcl
        change ε * z (j + 2) ≤ z (j + 1) + z j + c0 - z (j + 2)
        have h6 : z (j + 1) ≤ z j + z' j + c0 := hgold j hj
        have h7 := hz'' j hj
        have h8 := mul_le_mul_of_nonneg_right hε (hz (j + 2))
        linarith
  have h1 := step j
  have h2' := step (j + 1)
  have h3 := step (j + 2)
  have e : w (j + 3) = γ ^ 3 * w j + (γ ^ 2 + γ + 1) * c0 - (γ ^ 2 * L j + γ * L (j + 1) + L (j + 2)) := by
    have e1 : j + 2 + 1 = j + 3 := rfl
    have e2 : j + 1 + 1 = j + 2 := rfl
    rw [e1] at h3
    rw [e2] at h2'
    rw [h3, h2', h1]; ring
  have hloss : ε * z (j + 2) ≤ γ ^ 2 * L j + γ * L (j + 1) + L (j + 2) := by
    have a0 := Lnonneg j hj
    have a1 := Lnonneg (j + 1) (by omega)
    have a2 := Lnonneg (j + 2) (by omega)
    have hγ2 : 1 ≤ γ ^ 2 := one_le_pow₀ hγ1.le
    have b0 : L j ≤ γ ^ 2 * L j := le_mul_of_one_le_left a0 hγ2
    have b1 : L (j + 1) ≤ γ * L (j + 1) := le_mul_of_one_le_left a1 hγ1.le
    rcases hbig with h | h | h <;> linarith
  have : w (j + 3) ≤ γ ^ 3 * w j + (γ ^ 2 + γ + 1) * c0 - ε * z (j + 2) := by
    rw [e]; linarith
  exact this

/-! ## The theorem -/

/-- A place at which the approximating rationals change. -/
def IsMark (α : ℕ → ℚ) (k : ℕ) : Prop := 1 ≤ k ∧ α k ≠ α (k - 1)

lemma const_of_no_mark (α : ℕ → ℚ) {k J : ℕ} (h : k ≤ J)
    (hm : ∀ j, k < j → j ≤ J → ¬ IsMark α j) : α J = α k := by
  have ht := telescope α h
  have hempty : (Ioc k J).filter (fun j => α j ≠ α (j - 1)) = ∅ := by
    rw [filter_eq_empty_iff]
    intro j hj hne
    rw [mem_Ioc] at hj
    exact hm j hj.1 hj.2 ⟨by omega, hne⟩
  rw [hempty, sum_empty, sub_eq_zero] at ht
  exact ht

/-- If no mark of the base `l` with `l ^ j < V` lies after `k`, then `α k` is within `l / V` of `ξ`. -/
lemma close_of_no_mark {l : ℕ} (hl : 2 ≤ l) {ξ : ℝ} {α : ℕ → ℚ} (h : Approx l ξ α) {k V : ℕ}
    (hV : 2 ≤ V) (hm : ∀ j, IsMark α j → l ^ j < V → j ≤ k) :
    |ξ - (α k : ℝ)| ≤ l / V := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hV0 : (0 : ℝ) < V := by exact_mod_cast (show 0 < V by omega)
  set J := Nat.log l (V - 1) with hJ
  have h1 : l ^ J ≤ V - 1 := Nat.pow_log_le_self _ (by omega)
  have h2' : V - 1 < l ^ (J + 1) := Nat.lt_pow_succ_log_self (by omega) _
  have h3 : (V : ℝ) ≤ (l : ℝ) ^ (J + 1) := by
    have : V ≤ l ^ (J + 1) := by omega
    exact_mod_cast this
  have hone : (1 : ℝ) / (l : ℝ) ^ J ≤ l / V := by
    rw [div_le_div_iff₀ (pow_pos hl0 _) hV0, one_mul, ← pow_succ']
    exact h3
  rcases le_or_gt k J with hk | hk
  · have hc : α J = α k := by
      refine const_of_no_mark α hk fun j hkj hjJ hmk => ?_
      have h4 : l ^ j ≤ l ^ J := Nat.pow_le_pow_right (by omega) hjJ
      have := hm j hmk (by omega)
      omega
    rw [← hc]
    exact le_trans (h.close J) hone
  · refine le_trans (h.close k) ?_
    have h4 : (l : ℝ) ^ (J + 1) ≤ (l : ℝ) ^ k :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ l by omega)) hk
    refine le_trans (one_div_le_one_div_of_le hV0 (le_trans h3 h4)) ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ l by omega)) hV0.le

/-- An irrational number has marks beyond every place. -/
lemma exists_mark_gt {l : ℕ} (hl : 2 ≤ l) {ξ : ℝ} (hξ : Irrational ξ) {α : ℕ → ℚ}
    (h : Approx l ξ α) (n : ℕ) : ∃ k, n < k ∧ IsMark α k := by
  by_contra hcon
  push Not at hcon
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have hclose : ∀ J, n ≤ J → |ξ - (α n : ℝ)| ≤ 1 / (l : ℝ) ^ J := by
    intro J hJ
    have hc : α J = α n := const_of_no_mark α hJ fun j hj _ => hcon j hj
    rw [← hc]; exact h.close J
  have hpos : 0 < |ξ - (α n : ℝ)| := by
    refine abs_pos.2 (sub_ne_zero.2 ?_)
    exact fun e => hξ ⟨α n, e.symm⟩
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (1 / |ξ - (α n : ℝ)|) hl1
  have h1 := hclose (max n J) (le_max_left _ _)
  have h2' : (l : ℝ) ^ J ≤ (l : ℝ) ^ (max n J) := pow_le_pow_right₀ hl1.le (le_max_right _ _)
  have h3 : 1 / |ξ - (α n : ℝ)| < (l : ℝ) ^ (max n J) := lt_of_lt_of_le hJ h2'
  have h4 : 0 < (l : ℝ) ^ (max n J) := pow_pos (by linarith) _
  rw [div_lt_iff₀ hpos] at h3
  rw [le_div_iff₀ h4] at h1
  linarith

set_option maxHeartbeats 2000000 in
-- the enumeration of the marks and the application of the two lemmas
/-- **Beyond the golden ratio.**  `l true` and `l false` are the two coprime bases and `α t` the
approximating rationals of the base `l t`. -/
theorem beyond_golden (hM : Matveev) (l : Bool → ℕ) (hl : ∀ t, 2 ≤ l t)
    (hco : Nat.Coprime (l true) (l false)) :
    ∃ lam : ℝ, 1 < lam ∧ lam < goldenRatio ∧ ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ ξ : ℝ, Irrational ξ →
      (∀ z : ℤ, δ ≤ |ξ - z / (((l true : ℝ) - 1) * ((l false : ℝ) - 1))|) →
      ∀ α : Bool → ℕ → ℚ, (∀ t, Approx (l t) ξ (α t)) → ∀ n : ℕ, 1 ≤ n →
      log n / log lam - C ≤ (((marks (α true) n).card + (marks (α false) n).card : ℕ) : ℝ) := by
  have hlR : ∀ t, (2 : ℝ) ≤ l t := fun t => by exact_mod_cast hl t
  have hB : BakerTwo (l true) (l false) := bakerTwo_of_matveev hM _ _ (hl true) (hl false) hco
  set P : ℝ := max (l true : ℝ) (l false) with hP
  have hP2 : 2 ≤ P := le_trans (hlR true) (le_max_left _ _)
  have hlP : ∀ t, (l t : ℝ) ≤ P := by
    intro t
    cases t
    · exact le_max_right _ _
    · exact le_max_left _ _
  set G : ℝ := ((l true : ℝ) - 1) * ((l false : ℝ) - 1) with hG
  have hG1 : 1 ≤ G := by
    have a := hlR true
    have b := hlR false
    rw [hG]; nlinarith
  have hGt : ∀ t : Bool, ((l t : ℝ) - 1) * ((l (!t) : ℝ) - 1) = G := by
    intro t
    cases t
    · rw [hG, mul_comm]; rfl
    · rfl
  have hcot : ∀ t : Bool, Nat.Coprime (l t) (l (!t)) := by
    intro t
    cases t
    · exact hco.symm
    · exact hco
  have hBt : ∀ t : Bool, BakerTwo (l t) (l (!t)) := by
    intro t
    cases t
    · exact bakerTwo_symm hB
    · exact hB
  set c0 : ℝ := log (2 * G * P) with hc0def
  have hGP : 1 ≤ 2 * G * P := by nlinarith
  have hc00 : 0 ≤ c0 := log_nonneg hGP
  set K : ℝ := max (2 * G * P) (P ^ 3) with hK
  have hK1 : 1 ≤ K := le_trans hGP (le_max_left _ _)
  have hc0K : c0 ≤ K := by
    refine le_trans (log_le_sub_one_of_pos (by linarith)) ?_
    have := le_max_left (2 * G * P) (P ^ 3)
    linarith
  obtain ⟨ε1, Z1, hε10, hε18, hsm1⟩ :=
    no_two_small hM (l true) (l false) (hl true) (hl false) hco hB K hK1
  obtain ⟨ε2, Z2, hε20, hε28, hsm2⟩ :=
    no_two_small hM (l false) (l true) (hl false) (hl true) hco.symm (bakerTwo_symm hB) K hK1
  set ε : ℝ := min ε1 ε2 with hε
  have hε0 : 0 < ε := lt_min hε10 hε20
  have hε8 : ε ≤ 1 / 8 := le_trans (min_le_left _ _) hε18
  set Z : ℝ := max Z1 Z2 with hZ
  have hsm : ∀ (t : Bool) (N N' f : ℤ) (a m : ℕ), N ≠ 0 → N' ≠ 0 → f ≠ 0 →
      N * (l (!t) : ℤ) ^ a - f * (l t : ℤ) ^ m = -N' → |(f : ℝ)| ≤ K →
      |(N : ℝ)| ≤ exp (ε * ((m : ℝ) * log (l t)) + K) →
      |(N' : ℝ)| ≤ exp (ε * ((m : ℝ) * log (l t)) + K) →
      (a : ℝ) * log (l (!t)) ≤ (m : ℝ) * log (l t) + K → (m : ℝ) * log (l t) < Z := by
    intro t N N' f a m hN hN' hf hid hfK h1 h2' h3
    have hlog : 0 ≤ (m : ℝ) * log (l t) :=
      mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by linarith [hlR t]))
    have hmono : ∀ e : ℝ, ε ≤ e →
        exp (ε * ((m : ℝ) * log (l t)) + K) ≤ exp (e * ((m : ℝ) * log (l t)) + K) := by
      intro e he
      refine exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right he hlog
      linarith
    cases t
    · exact lt_of_lt_of_le (hsm2 N N' f a m hN hN' hf hid hfK
        (le_trans h1 (hmono ε2 (min_le_right _ _))) (le_trans h2' (hmono ε2 (min_le_right _ _))) h3)
        (le_max_right _ _)
    · exact lt_of_lt_of_le (hsm1 N N' f a m hN hN' hf hid hfK
        (le_trans h1 (hmono ε1 (min_le_left _ _))) (le_trans h2' (hmono ε1 (min_le_left _ _))) h3)
        (le_max_left _ _)
  -- the growth rate
  set γ := goldenRatio with hγ
  have hγ1 : 1 < γ := one_lt_goldenRatio
  have hγ0 : 0 < γ := goldenRatio_pos
  set μ : ℝ := γ ^ 3 - ε / (2 * γ) with hμ
  have hγ3 : 1 < γ ^ 3 - 1 := by
    have h1 : γ ^ 3 = 2 * γ + 1 := by
      have := goldenRatio_sq
      rw [← hγ] at this
      linear_combination (γ + 1) * this
    rw [h1]; linarith
  have hεγ : 0 < ε / (2 * γ) := div_pos hε0 (by linarith)
  have hεγ1 : ε / (2 * γ) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hμ1 : 1 < μ := by rw [hμ]; linarith
  have hμγ : μ < γ ^ 3 := by rw [hμ]; linarith
  set lam : ℝ := μ ^ ((1 : ℝ) / 3) with hlam
  have hlam1 : 1 < lam := one_lt_rpow hμ1 (by norm_num)
  have hlam3 : lam ^ 3 = μ := by
    rw [hlam, ← rpow_natCast, ← rpow_mul (by linarith)]
    norm_num
  have hlamγ : lam < γ := by
    refine lt_of_pow_lt_pow_left₀ 3 hγ0.le ?_
    rw [hlam3]; exact hμγ
  refine ⟨lam, hlam1, hlamγ, fun δ hδ => ?_⟩
  -- the threshold, which depends on `δ` and the bases only
  set c2 : ℝ := (γ ^ 2 + γ + 1) * c0 with hc2
  set T : ℝ := max (max (Z + 1) (log (P / δ) + 1)) (max (log (2 * G * P) + 1)
    (2 * γ * c2 / ε + (c0 + K) / ε + 1)) with hT
  set W : ℝ := 2 * (4 * T + 3 * c0) with hW
  refine ⟨-(log (log (min (l true) (l false) : ℕ)) / log lam) + log W / log lam + 4,
    fun ξ hξ hdist α hα n hn => ?_⟩
  -- the integer heights of the marks
  set S : ℕ → Prop := fun V => V = 1 ∨ ∃ t k, IsMark (α t) k ∧ V = l t ^ k with hS
  have hSinf : (setOf S).Infinite := by
    refine Set.infinite_of_forall_exists_gt fun a => ?_
    obtain ⟨k, hk, hm⟩ := exists_mark_gt (hl true) hξ (hα true) a
    refine ⟨l true ^ k, Or.inr ⟨true, k, hm, rfl⟩, lt_trans hk ?_⟩
    exact Nat.lt_pow_self (by have := hl true; omega)
  set v : ℕ → ℕ := Nat.nth S with hv
  have hvmono : StrictMono v := Nat.nth_strictMono hSinf
  have hvS : ∀ i, S (v i) := fun i => Nat.nth_mem_of_infinite hSinf i
  have hpow2 : ∀ t k, 1 ≤ k → 2 ≤ l t ^ k := fun t k hk =>
    le_trans (hl t) (Nat.le_self_pow (by omega) _)
  have hS1 : ∀ x, S x → 1 ≤ x := by
    rintro x (h | ⟨t, k, hm, h⟩)
    · omega
    · have := hpow2 t k hm.1; omega
  have hv0 : v 0 = 1 := by
    rw [hv, Nat.nth_zero]
    refine le_antisymm (Nat.sInf_le (show (1 : ℕ) ∈ setOf S from Or.inl rfl)) ?_
    exact le_csInf hSinf.nonempty fun x hx => hS1 x hx
  have hv2 : ∀ i, 1 ≤ i → 2 ≤ v i := by
    intro i hi
    have := hvmono (show 0 < i by omega)
    rw [hv0] at this; omega
  have hvge : ∀ i, i + 1 ≤ v i := by
    intro i
    induction i with
    | zero => rw [hv0]
    | succ i ih =>
      have h2' : v i < v (i + 1) := hvmono (Nat.lt_succ_self i)
      omega
  have hnext : ∀ i x, S x → v i < x → v (i + 1) ≤ x := by
    intro i x hx hlt
    classical
    have h1 : Nat.nth S (Nat.count S x) = x := Nat.nth_count hx
    have h2' : i < Nat.count S x := by
      by_contra h
      rw [not_lt] at h
      have h3 : v (Nat.count S x) ≤ v i := hvmono.monotone h
      rw [hv] at h3 hlt
      omega
    have h4 := hvmono.monotone (show i + 1 ≤ Nat.count S x by omega)
    rw [hv] at h4 ⊢
    omega
  -- the base and the place of the `i`-th mark
  have hdata : ∀ i, 1 ≤ i → ∃ t : Bool, ∃ k, IsMark (α t) k ∧ v i = l t ^ k := by
    intro i hi
    rcases hvS i with h | h
    · have := hv2 i hi; omega
    · exact h
  have huniq : ∀ (t : Bool) (k j : ℕ), 1 ≤ k → l t ^ k ≠ l (!t) ^ j := by
    intro t k j hk h
    have hc : Nat.Coprime (l t ^ k) (l (!t) ^ j) := (hcot t).pow _ _
    rw [← h, Nat.coprime_self] at hc
    have := hpow2 t k hk; omega
  choose! bt kk hmk hvk using hdata
  classical
  set kp : ℕ → ℕ := fun i => Nat.findGreatest
    (fun j => (j = 0 ∨ IsMark (α (!bt i)) j) ∧ l (!bt i) ^ j < v i) (v i) with hkp
  have kp_spec : ∀ i, 1 ≤ i → (kp i = 0 ∨ IsMark (α (!bt i)) (kp i)) ∧ l (!bt i) ^ kp i < v i := by
    intro i hi
    have h0 : (0 = 0 ∨ IsMark (α (!bt i)) 0) ∧ l (!bt i) ^ 0 < v i :=
      ⟨Or.inl rfl, by rw [pow_zero]; exact hv2 i hi⟩
    exact Nat.findGreatest_spec (P := fun j => (j = 0 ∨ IsMark (α (!bt i)) j) ∧ l (!bt i) ^ j < v i)
      (Nat.zero_le (v i)) h0
  have kp_max : ∀ i j, IsMark (α (!bt i)) j → l (!bt i) ^ j < v i → j ≤ kp i := by
    intro i j hj hlt
    refine Nat.le_findGreatest ?_ ⟨Or.inr hj, hlt⟩
    have : j < l (!bt i) ^ j := Nat.lt_pow_self (by have := hl (!bt i); omega)
    omega
  -- no mark of either base after these two places and before the next height
  have nm_other : ∀ i, 1 ≤ i → ∀ j, IsMark (α (!bt i)) j → l (!bt i) ^ j < v (i + 1) → j ≤ kp i := by
    intro i hi j hj hlt
    refine kp_max i j hj ?_
    have hSj : S (l (!bt i) ^ j) := Or.inr ⟨_, j, hj, rfl⟩
    have h1 : l (!bt i) ^ j ≤ v i := by
      by_contra h
      have := hnext i _ hSj (not_le.1 h)
      omega
    refine lt_of_le_of_ne h1 fun h => ?_
    rw [hvk i hi] at h
    exact huniq (bt i) (kk i) j (hmk i hi).1 h.symm
  have nm_same : ∀ i, 1 ≤ i → ∀ j, IsMark (α (bt i)) j → l (bt i) ^ j < v (i + 1) → j ≤ kk i := by
    intro i hi j hj hlt
    have hSj : S (l (bt i) ^ j) := Or.inr ⟨_, j, hj, rfl⟩
    have h1 : l (bt i) ^ j ≤ v i := by
      by_contra h
      have := hnext i _ hSj (not_le.1 h)
      omega
    rw [hvk i hi] at h1
    exact (Nat.pow_le_pow_iff_right (by have := hl (bt i); omega)).1 h1
  set u : ℕ → ℕ := fun i => l (!bt i) ^ kp i with hu
  have hu1 : ∀ i, 1 ≤ u i := fun i => Nat.one_le_pow _ _ (by have := hl (!bt i); omega)
  have hSu : ∀ i, 1 ≤ i → S (u i) := by
    intro i hi
    rcases (kp_spec i hi).1 with h | h
    · left
      show l (!bt i) ^ kp i = 1
      rw [h, pow_zero]
    · exact Or.inr ⟨_, _, h, rfl⟩
  have hu_prev : ∀ i, 1 ≤ i → u i ≤ v (i - 1) := by
    intro i hi
    by_contra h
    have h1 := hnext (i - 1) (u i) (hSu i hi) (not_le.1 h)
    have e : i - 1 + 1 = i := by omega
    rw [e] at h1
    exact absurd (kp_spec i hi).2 (not_lt.2 h1)
  -- the integer of the `i`-th mark
  have hNex : ∀ i, ∃ N : ℤ, (N : ℚ) = ((l (bt i) : ℚ) - 1) * ((l (!bt i) : ℚ) - 1)
      * (l (bt i) : ℚ) ^ kk i * (l (!bt i) : ℚ) ^ kp i * (α (bt i) (kk i) - α (!bt i) (kp i)) := by
    intro i
    obtain ⟨r, hr⟩ := (hα (bt i)).num (kk i)
    obtain ⟨s', hs'⟩ := (hα (!bt i)).num (kp i)
    exact anchor_int (hl (bt i)) (hl (!bt i)) hr hs'
  choose Nf hNf using hNex
  have hclose : ∀ i, 1 ≤ i → |ξ - (α (bt i) (kk i) : ℝ)| ≤ P / v (i + 1) ∧
      |ξ - (α (!bt i) (kp i) : ℝ)| ≤ P / v (i + 1) := by
    intro i hi
    have h2' : 2 ≤ v (i + 1) := hv2 (i + 1) (by omega)
    have hv0' : (0 : ℝ) ≤ v (i + 1) := Nat.cast_nonneg _
    exact ⟨le_trans (close_of_no_mark (hl _) (hα _) h2' (nm_same i hi))
        (div_le_div_of_nonneg_right (hlP _) hv0'),
      le_trans (close_of_no_mark (hl _) (hα _) h2' (nm_other i hi))
        (div_le_div_of_nonneg_right (hlP _) hv0')⟩
  have hNsize : ∀ i, 1 ≤ i → |(Nf i : ℝ)| * v (i + 1) ≤ 2 * G * P * v i * u i := by
    intro i hi
    have hV : (0 : ℝ) < v (i + 1) := by exact_mod_cast (show 0 < v (i + 1) by
      have := hv2 (i + 1) (by omega); omega)
    have e : (Nf i : ℝ) = G * (v i : ℝ) * (u i : ℝ)
        * ((α (bt i) (kk i) : ℝ) - (α (!bt i) (kp i) : ℝ)) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) (hNf i)
      push_cast at this
      rw [this, ← hGt (bt i), hvk i hi]
      simp only [hu]
      push_cast
      ring
    have hd : |(α (bt i) (kk i) : ℝ) - (α (!bt i) (kp i) : ℝ)| ≤ 2 * P / v (i + 1) := by
      have h1 := (hclose i hi).1
      have h2' := (hclose i hi).2
      have h3 := abs_sub_le (α (bt i) (kk i) : ℝ) ξ (α (!bt i) (kp i) : ℝ)
      rw [abs_sub_comm (α (bt i) (kk i) : ℝ) ξ] at h3
      have e2 : 2 * P / (v (i + 1) : ℝ) = P / v (i + 1) + P / v (i + 1) := by ring
      linarith
    have h4 : 0 ≤ G * (v i : ℝ) * (u i : ℝ) := by
      have : (0 : ℝ) ≤ G := by linarith
      positivity
    rw [e, abs_mul, abs_of_nonneg h4]
    have h5 := mul_le_mul_of_nonneg_left hd h4
    have h6 := mul_le_mul_of_nonneg_right h5 hV.le
    refine le_trans h6 (le_of_eq ?_)
    field_simp
  have hNne : ∀ i, 1 ≤ i → P / δ < v (i + 1) → Nf i ≠ 0 := by
    intro i hi hbig h0
    have hV : (0 : ℝ) < v (i + 1) := by exact_mod_cast (show 0 < v (i + 1) by
      have := hv2 (i + 1) (by omega); omega)
    have hab : α (bt i) (kk i) = α (!bt i) (kp i) := by
      have h1 := hNf i
      rw [h0, Int.cast_zero] at h1
      have a1 : (2 : ℚ) ≤ l (bt i) := by exact_mod_cast hl (bt i)
      have a2 : (2 : ℚ) ≤ l (!bt i) := by exact_mod_cast hl (!bt i)
      have hne : ((l (bt i) : ℚ) - 1) * ((l (!bt i) : ℚ) - 1)
          * (l (bt i) : ℚ) ^ kk i * (l (!bt i) : ℚ) ^ kp i ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero _ ?_)) (pow_ne_zero _ ?_)
        · intro h; linarith
        · intro h; linarith
        · intro h; linarith
        · intro h; linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left hne)
    obtain ⟨r, hr⟩ := (hα (bt i)).num (kk i)
    obtain ⟨s', hs'⟩ := (hα (!bt i)).num (kp i)
    rw [← hab] at hs'
    obtain ⟨z, hz⟩ := common_value (hl (bt i)) (hl (!bt i)) (hcot (bt i)) hr hs'
    have h2' : (α (bt i) (kk i) : ℝ) = (z : ℝ) / G := by
      have := congrArg (fun q : ℚ => (q : ℝ)) hz
      push_cast at this
      rw [this, ← hGt (bt i)]
    have h3 := hdist z
    rw [← h2'] at h3
    have h4 := le_trans h3 (hclose i hi).1
    rw [le_div_iff₀ hV] at h4
    rw [div_lt_iff₀ hδ] at hbig
    linarith
  -- logarithms of the heights
  set zz : ℕ → ℝ := fun i => log (v i) with hzz
  set zp : ℕ → ℝ := fun i => log (u i) with hzp
  have hvpos : ∀ i, (0 : ℝ) < v i := fun i => by
    exact_mod_cast (show 0 < v i by have := hvge i; omega)
  have hupos : ∀ i, (0 : ℝ) < u i := fun i => by
    exact_mod_cast (show 0 < u i by have := hu1 i; omega)
  have hzz0 : ∀ i, 0 ≤ zz i := fun i => log_nonneg (by
    exact_mod_cast (show 1 ≤ v i by have := hvge i; omega))
  have hzzmono : Monotone zz := fun i j h =>
    log_le_log (hvpos i) (by exact_mod_cast hvmono.monotone h)
  have hzpz : ∀ i, 1 ≤ i → zp i ≤ zz (i - 1) := fun i hi =>
    log_le_log (hupos i) (by exact_mod_cast hu_prev i hi)
  have hzk : ∀ i, 1 ≤ i → zz i = (kk i : ℝ) * log (l (bt i)) := by
    intro i hi
    simp only [hzz]
    rw [hvk i hi, Nat.cast_pow, log_pow]
  have hzpk : ∀ i, zp i = (kp i : ℝ) * log (l (!bt i)) := by
    intro i
    simp only [hzp, hu]
    rw [Nat.cast_pow, log_pow]
  have hbig_of : ∀ i, T ≤ zz i → P / δ < v i := by
    intro i hi
    have h1 : log (P / δ) + 1 ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
    have h2' : log (P / δ) < log (v i) := by
      have h3 : log (P / δ) + 1 ≤ zz i := le_trans h1 hi
      simp only [hzz] at h3
      linarith
    exact (log_lt_log_iff (div_pos (by linarith) hδ) (hvpos i)).1 h2'
  have hNabs : ∀ i, 1 ≤ i → |(Nf i : ℝ)| ≤ exp (zz i + zp i - zz (i + 1) + c0) := by
    intro i hi
    have e : exp (zz i + zp i - zz (i + 1) + c0) = 2 * G * P * v i * u i / v (i + 1) := by
      simp only [hzz, hzp, hc0def]
      rw [exp_add, exp_sub, exp_add, exp_log (hvpos i), exp_log (hupos i),
        exp_log (hvpos (i + 1)), exp_log (by linarith : (0 : ℝ) < 2 * G * P)]
      ring
    rw [e, le_div_iff₀ (hvpos (i + 1))]
    exact hNsize i hi
  have hgold : ∀ i, 1 ≤ i → P / δ < v (i + 1) → zz (i + 1) ≤ zz i + zp i + c0 := by
    intro i hi hbig
    have h1 : (1 : ℝ) ≤ |(Nf i : ℝ)| := by exact_mod_cast Int.one_le_abs (hNne i hi hbig)
    have h2' := le_trans h1 (hNabs i hi)
    have h3 := log_le_log one_pos h2'
    rw [log_one, log_exp] at h3
    linarith
  -- the first mark is early
  have hv1 : zz 1 ≤ max (log (P / δ)) (log (2 * G * P)) := by
    have hbase : ∀ t : Bool, |ξ - (α t 0 : ℝ)| ≤ P / v 1 := by
      intro t
      refine le_trans (close_of_no_mark (hl t) (hα t) (hv2 1 le_rfl) fun j hj hlt => ?_)
        (div_le_div_of_nonneg_right (hlP t) (hvpos 1).le)
      have hSj : S (l t ^ j) := Or.inr ⟨t, j, hj, rfl⟩
      have h1 := hnext 0 _ hSj (by rw [hv0]; have := hpow2 t j hj.1; omega)
      simp only [Nat.zero_add] at h1
      omega
    obtain ⟨r, hr⟩ := (hα true).num 0
    obtain ⟨s', hs'⟩ := (hα false).num 0
    by_cases hab : α true 0 = α false 0
    · rw [← hab] at hs'
      obtain ⟨z, hz⟩ := common_value (hl true) (hl false) hco hr hs'
      have h2' : (α true 0 : ℝ) = (z : ℝ) / G := by
        have := congrArg (fun q : ℚ => (q : ℝ)) hz
        push_cast at this
        rw [this, hG]
      have h3 := hdist z
      rw [← h2'] at h3
      have h4 := le_trans h3 (hbase true)
      rw [le_div_iff₀ (hvpos 1)] at h4
      have h5 : (v 1 : ℝ) ≤ P / δ := by rw [le_div_iff₀ hδ]; linarith
      exact le_trans (log_le_log (hvpos 1) h5) (le_max_left _ _)
    · obtain ⟨N, hN⟩ := anchor_int (n := 0) (m := 0) (hl true) (hl false) hr hs'
      have hN0 : N ≠ 0 := by
        intro h
        rw [h, Int.cast_zero, pow_zero, pow_zero, mul_one, mul_one] at hN
        have a1 : (2 : ℚ) ≤ l true := by exact_mod_cast hl true
        have a2 : (2 : ℚ) ≤ l false := by exact_mod_cast hl false
        have hne : ((l true : ℚ) - 1) * ((l false : ℚ) - 1) ≠ 0 :=
          mul_ne_zero (fun h => by linarith) (fun h => by linarith)
        exact hab (sub_eq_zero.1 ((mul_eq_zero.1 hN.symm).resolve_left hne))
      have h1 : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs hN0
      have e : (N : ℝ) = G * ((α true 0 : ℝ) - (α false 0 : ℝ)) := by
        have := congrArg (fun q : ℚ => (q : ℝ)) hN
        push_cast at this
        rw [this, hG]
        ring
      have hd : |(α true 0 : ℝ) - (α false 0 : ℝ)| ≤ 2 * P / v 1 := by
        have h3 := abs_sub_le (α true 0 : ℝ) ξ (α false 0 : ℝ)
        rw [abs_sub_comm (α true 0 : ℝ) ξ] at h3
        have a1 := hbase true
        have a2 := hbase false
        have e2 : 2 * P / (v 1 : ℝ) = P / v 1 + P / v 1 := by ring
        linarith
      have h4 : (v 1 : ℝ) ≤ 2 * G * P := by
        have h5 : |(N : ℝ)| ≤ G * (2 * P / v 1) := by
          rw [e, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ G)]
          exact mul_le_mul_of_nonneg_left hd (by linarith)
        have h6 := le_trans h1 h5
        have h7 : G * (2 * P / (v 1 : ℝ)) = 2 * G * P / v 1 := by ring
        rw [h7, le_div_iff₀ (hvpos 1), one_mul] at h6
        exact h6
      exact le_trans (log_le_log (hvpos 1) h4) (le_max_right _ _)
  -- the first index beyond the threshold
  have hunb : ∃ i, T ≤ zz i := by
    obtain ⟨i, hi⟩ := exists_nat_gt (exp T)
    refine ⟨i, ?_⟩
    have h1 : exp T ≤ (v i : ℝ) := by
      refine le_trans hi.le ?_
      exact_mod_cast (show i ≤ v i by have := hvge i; omega)
    have h2' := log_le_log (exp_pos T) h1
    rwa [log_exp] at h2'
  set J := Nat.find hunb with hJ
  have hJspec : T ≤ zz J := Nat.find_spec hunb
  have hJmin : ∀ i, i < J → zz i < T := fun i hi => not_le.1 (Nat.find_min hunb hi)
  have hT_P : log (P / δ) + 1 ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have hT_G : log (2 * G * P) + 1 ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
  have hT_Z : Z + 1 ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
  have hT_c : 2 * γ * c2 / ε + (c0 + K) / ε + 1 ≤ T := le_trans (le_max_right _ _) (le_max_right _ _)
  have hc20 : 0 ≤ c2 := by
    rw [hc2]
    have : 0 ≤ γ ^ 2 + γ + 1 := by positivity
    exact mul_nonneg this hc00
  have hcK0 : 0 ≤ c0 + K := by linarith
  have hT1 : 1 ≤ T := by
    have a : 0 ≤ 2 * γ * c2 / ε := div_nonneg (mul_nonneg (by linarith) hc20) hε0.le
    have b : 0 ≤ (c0 + K) / ε := div_nonneg hcK0 hε0.le
    linarith
  have hJ2 : 2 ≤ J := by
    have h0 : zz 0 < T := by
      have : zz 0 = 0 := by simp only [hzz]; rw [hv0]; simp
      linarith
    have h1' : zz 1 < T := by
      refine lt_of_le_of_lt hv1 (max_lt (by linarith) (by linarith))
    by_contra h
    rw [not_le] at h
    have : J = 0 ∨ J = 1 := by omega
    rcases this with h | h
    · rw [h] at hJspec; linarith
    · rw [h] at hJspec; linarith
  have hbigJ : ∀ i, J ≤ i → T ≤ zz i := fun i hi => le_trans hJspec (hzzmono hi)
  -- the three structural facts
  have hother : ∀ i, 1 ≤ i → bt (i + 1) ≠ bt i → bt (i + 1) = !bt i ∧ kp (i + 1) = kk i := by
    intro i hi hne
    have hb : bt (i + 1) = !bt i := by
      revert hne; cases bt (i + 1) <;> cases bt i <;> simp
    have hbb : (!bt (i + 1)) = bt i := by rw [hb, Bool.not_not]
    refine ⟨hb, le_antisymm ?_ ?_⟩
    · have hsp := kp_spec (i + 1) (by omega)
      rcases hsp.1 with h | h
      · omega
      · rw [hbb] at h
        have h2' := hsp.2
        rw [hbb] at h2'
        exact nm_same i hi _ h h2'
    · refine kp_max (i + 1) (kk i) ?_ ?_
      · rw [hbb]; exact hmk i hi
      · rw [hbb, ← hvk i hi]; exact hvmono (Nat.lt_succ_self i)
  have hsameb : ∀ i, 1 ≤ i → bt (i + 1) = bt i → kp (i + 1) = kp i := by
    intro i hi heq
    have hbb : (!bt (i + 1)) = !bt i := by rw [heq]
    have hlt : v i < v (i + 1) := hvmono (Nat.lt_succ_self i)
    refine le_antisymm ?_ ?_
    · have hsp := kp_spec (i + 1) (by omega)
      rcases hsp.1 with h | h
      · omega
      · rw [hbb] at h
        have h2' := hsp.2
        rw [hbb] at h2'
        exact nm_other i hi _ h h2'
    · have hsp := kp_spec i hi
      rcases hsp.1 with h | h
      · omega
      · refine kp_max (i + 1) (kp i) (by rw [hbb]; exact h) ?_
        rw [hbb]
        exact lt_trans hsp.2 hlt
  have htwice : ∀ i, J ≤ i → bt (i + 1) ≠ bt i →
      ε * zz i < zz i + zp i - zz (i + 1) ∨ ε * zz i < zz (i + 1) + zp (i + 1) - zz (i + 2) := by
    intro i hiJ hne
    have hi : 1 ≤ i := by omega
    obtain ⟨hb, hkpk⟩ := hother i hi hne
    have hbb : (!bt (i + 1)) = bt i := by rw [hb, Bool.not_not]
    by_contra hcon
    push Not at hcon
    obtain ⟨hs1, hs2⟩ := hcon
    have hP1 : P / δ < v (i + 1) := hbig_of (i + 1) (hbigJ _ (by omega))
    have hP2' : P / δ < v (i + 2) := hbig_of (i + 2) (hbigJ _ (by omega))
    have hN1 : Nf i ≠ 0 := hNne i hi hP1
    have hN2 : Nf (i + 1) ≠ 0 := hNne (i + 1) (by omega) hP2'
    -- consecutive marks of the other base
    have hlt_pos : l (!bt i) ^ kp i < l (!bt i) ^ kk (i + 1) := by
      have h1 := (kp_spec i hi).2
      have h2' : v (i + 1) = l (!bt i) ^ kk (i + 1) := by rw [hvk (i + 1) (by omega), hb]
      exact lt_trans h1 (by rw [← h2']; exact hvmono (Nat.lt_succ_self i))
    have hkl : kp i < kk (i + 1) :=
      (Nat.pow_lt_pow_iff_right (by have := hl (!bt i); omega)).1 hlt_pos
    have hmark1 : IsMark (α (!bt i)) (kk (i + 1)) := by rw [← hb]; exact hmk (i + 1) (by omega)
    have hconst : α (!bt i) (kk (i + 1) - 1) = α (!bt i) (kp i) := by
      refine const_of_no_mark _ (by omega) fun j h1 h2' hm => ?_
      have h3 : l (!bt i) ^ j < v (i + 1) := by
        have e : v (i + 1) = l (!bt i) ^ kk (i + 1) := by rw [hvk (i + 1) (by omega), hb]
        rw [e]
        exact (Nat.pow_lt_pow_iff_right (by have := hl (!bt i); omega)).2
          (by have := hmark1.1; omega)
      have := nm_other i hi j hm h3
      omega
    obtain ⟨f', hf', hstep⟩ := (hα (!bt i)).step (kk (i + 1)) hmark1.1
    rw [hconst] at hstep
    have hf'0 : f' ≠ 0 := by
      intro h
      rw [h, Int.cast_zero, zero_div, sub_eq_zero] at hstep
      exact hmark1.2 (by rw [hconst]; exact hstep)
    set f : ℤ := f' * ((l (bt i) : ℤ) - 1) with hf
    have hf0 : f ≠ 0 := by
      refine mul_ne_zero hf'0 ?_
      have := hl (bt i); omega
    set a : ℕ := kk (i + 1) - kp i with ha
    have hid : Nf i * (l (!bt i) : ℤ) ^ a - f * (l (bt i) : ℤ) ^ kk i = -(Nf (i + 1)) := by
      have hq : (Nf i : ℚ) * (l (!bt i) : ℚ) ^ a - (f : ℚ) * (l (bt i) : ℚ) ^ kk i
          = -(Nf (i + 1) : ℚ) := by
        have h1 := hNf i
        have h2' := hNf (i + 1)
        rw [hbb, hb, hkpk] at h2'
        have hpow : (l (!bt i) : ℚ) ^ kk (i + 1) = (l (!bt i) : ℚ) ^ kp i * (l (!bt i) : ℚ) ^ a := by
          rw [← pow_add, ha, Nat.add_sub_cancel' hkl.le]
        have a1 : (2 : ℚ) ≤ l (!bt i) := by exact_mod_cast hl (!bt i)
        have hden : (((l (!bt i) : ℚ) - 1) * (l (!bt i) : ℚ) ^ kk (i + 1)) ≠ 0 :=
          mul_ne_zero (fun h => by linarith) (pow_ne_zero _ (fun h => by linarith))
        have hs : (α (!bt i) (kk (i + 1)) - α (!bt i) (kp i))
            * (((l (!bt i) : ℚ) - 1) * (l (!bt i) : ℚ) ^ kk (i + 1)) = (f' : ℚ) := by
          rw [hstep]
          exact div_mul_cancel₀ _ hden
        rw [hpow] at hs
        rw [h1, h2', hf, hpow]
        push_cast
        linear_combination (((l (bt i) : ℚ) - 1) * (l (bt i) : ℚ) ^ kk i) * hs
      exact_mod_cast hq
    have hfK : |(f : ℝ)| ≤ K := by
      have a1 := hlR (bt i)
      have a2 := hlR (!bt i)
      have h1 : |(f : ℝ)| = |(f' : ℝ)| * ((l (bt i) : ℝ) - 1) := by
        rw [hf]; push_cast
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (l (bt i) : ℝ) - 1)]
      have h2' : |(f' : ℝ)| ≤ P ^ 2 := by
        refine le_trans hf' (pow_le_pow_left₀ (by linarith) ?_ 2)
        have := hlP (!bt i); linarith
      have h3 : (l (bt i) : ℝ) - 1 ≤ P := by have := hlP (bt i); linarith
      refine le_trans ?_ (le_max_right _ _)
      rw [h1, pow_succ]
      exact mul_le_mul h2' h3 (by linarith) (by positivity)
    have hzm : (kk i : ℝ) * log (l (bt i)) = zz i := (hzk i hi).symm
    have hsz : ∀ s : ℝ, s ≤ ε * zz i → exp (s + c0) ≤ exp (ε * zz i + K) := fun s hs =>
      exp_le_exp.mpr (by linarith)
    have hNa : |(Nf i : ℝ)| ≤ exp (ε * zz i + K) := le_trans (hNabs i hi) (hsz _ hs1)
    have hNb : |(Nf (i + 1) : ℝ)| ≤ exp (ε * zz i + K) :=
      le_trans (hNabs (i + 1) (by omega)) (hsz _ hs2)
    have haz : (a : ℝ) * log (l (!bt i)) ≤ zz i + K := by
      have h1 : (a : ℝ) * log (l (!bt i)) = zz (i + 1) - zp i := by
        rw [hzk (i + 1) (by omega), hb, hzpk i, ha, Nat.cast_sub hkl.le]
        ring
      have h2' := hgold i hi hP1
      rw [h1]; linarith
    have hlt := hsm (bt i) (Nf i) (Nf (i + 1)) f a (kk i) hN1 hN2 hf0 hid hfK
      (by rw [hzm]; exact hNa) (by rw [hzm]; exact hNb) (by rw [hzm]; exact haz)
    rw [hzm] at hlt
    have := hbigJ i hiJ
    linarith
  -- three steps at a time
  have h3 : ∀ j, J ≤ j → zz (j + 4) + zz (j + 3) / γ
      ≤ γ ^ 3 * (zz (j + 1) + zz j / γ) + c2 - ε * zz (j + 2) := by
    intro j hj
    refine three_steps zz zp bt c0 ε hε0 hε8 hc00 J hzz0 ?_ ?_ ?_ ?_ ?_ htwice j hj
    · intro i hi
      have := hzpz (i + 1) (by omega)
      simpa using this
    · intro i hi
      exact le_trans (hzpz i (by omega)) (hzzmono (by omega))
    · intro i hi heq
      have h1 := hsameb i (by omega) heq
      rw [hzpk (i + 1), hzpk i, h1, heq]
    · intro i hi hne
      obtain ⟨hb, hkpk⟩ := hother i (by omega) hne
      rw [hzpk (i + 1), hzk i (by omega), hkpk, hb, Bool.not_not]
    · intro i hi
      exact hgold i (by omega) (hbig_of (i + 1) (hbigJ _ (by omega)))
  set w : ℕ → ℝ := fun i => zz (i + 1) + zz i / γ with hw
  have hwz : ∀ i, zz (i + 1) ≤ w i := fun i => by
    have : 0 ≤ zz i / γ := div_nonneg (hzz0 i) hγ0.le
    simp only [hw]; linarith
  have hwmono : Monotone w := fun i j h => by
    simp only [hw]
    exact add_le_add (hzzmono (by omega)) (div_le_div_of_nonneg_right (hzzmono h) hγ0.le)
  have hw3 : ∀ j, J ≤ j → w (j + 3) ≤ μ * w j := by
    intro j hj
    have h1 := h3 j hj
    have h2' : w j ≤ γ * zz (j + 2) := by
      have a1 : zz (j + 1) ≤ zz (j + 2) := hzzmono (by omega)
      have a2 : zz j / γ ≤ zz (j + 2) / γ := div_le_div_of_nonneg_right (hzzmono (by omega)) hγ0.le
      have a3 : zz (j + 2) + zz (j + 2) / γ = γ * zz (j + 2) := by
        have e : zz (j + 2) / γ = (γ - 1) * zz (j + 2) := by
          rw [div_eq_iff hγ0.ne']
          have := goldenRatio_sq
          rw [← hγ] at this
          linear_combination (-(zz (j + 2))) * this
        rw [e]; ring
      simp only [hw]; linarith
    have h4 : ε / γ * w j ≤ ε * zz (j + 2) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hγ0]
      have := mul_le_mul_of_nonneg_left h2' hε0.le
      linarith
    have h5 : c2 ≤ ε / (2 * γ) * w j := by
      have a1 : T ≤ w j := le_trans (hbigJ (j + 1) (by omega)) (hwz j)
      have a2 : 2 * γ * c2 / ε ≤ w j := by
        have a3 : 0 ≤ (c0 + K) / ε := div_nonneg hcK0 hε0.le
        linarith
      rw [div_le_iff₀ hε0] at a2
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0 : ℝ) < 2 * γ)]
      linarith
    have e : ε / γ * w j = 2 * (ε / (2 * γ) * w j) := by field_simp
    have e2 : μ * w j = γ ^ 3 * w j - ε / (2 * γ) * w j := by rw [hμ]; ring
    have h6 : w (j + 3) ≤ γ ^ 3 * w j + c2 - ε * zz (j + 2) := h1
    linarith
  have hiter : ∀ k, w (J + 3 * k) ≤ μ ^ k * w J := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : J + 3 * (k + 1) = (J + 3 * k) + 3 := by ring
      rw [e]
      refine le_trans (hw3 _ (by omega)) ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by linarith)
  -- bound for `w J` in terms of the threshold
  have hwJ : w J ≤ W := by
    have hJ1 : 1 ≤ J - 1 := by omega
    have e1 : J - 1 + 1 = J := by omega
    have h1 : zz J ≤ 2 * T + c0 := by
      have hg := hgold (J - 1) hJ1 (by rw [e1]; exact hbig_of J hJspec)
      rw [e1] at hg
      have a1 := hJmin (J - 1) (by omega)
      have a2 : zp (J - 1) ≤ zz (J - 1) :=
        le_trans (hzpz (J - 1) hJ1) (hzzmono (by omega))
      linarith
    have h2' : zz (J + 1) ≤ 2 * zz J + c0 := by
      have hg := hgold J (by omega) (hbig_of (J + 1) (hbigJ _ (by omega)))
      have a2 : zp J ≤ zz J := le_trans (hzpz J (by omega)) (hzzmono (by omega))
      linarith
    have h4 : w J ≤ 2 * zz (J + 1) := by
      have a1 : zz J / γ ≤ zz (J + 1) := by
        refine le_trans (div_le_self (hzz0 J) hγ1.le) (hzzmono (by omega))
      simp only [hw]; linarith
    rw [hW]; linarith
  have hWpos : 0 < W := by rw [hW]; linarith
  have hgrow : ∀ m, J ≤ m → zz m ≤ lam ^ (m + 2) * W := by
    intro m hm
    set k := (m - J + 2) / 3 with hk
    have h1 : m ≤ J + 3 * k := by omega
    have h2' : 3 * k ≤ m + 2 := by omega
    have h4 : zz m ≤ w (J + 3 * k) :=
      le_trans (hzzmono (show m ≤ J + 3 * k + 1 by omega)) (hwz _)
    have h5 : μ ^ k = lam ^ (3 * k) := by rw [pow_mul, hlam3]
    have h6 : lam ^ (3 * k) ≤ lam ^ (m + 2) := pow_le_pow_right₀ hlam1.le h2'
    refine le_trans h4 (le_trans (hiter k) ?_)
    rw [h5]
    exact mul_le_mul h6 hwJ (le_trans (hzz0 _) (le_trans (hzzmono (Nat.le_succ J)) (hwz J)))
      (pow_nonneg (by linarith) _)
  -- counting
  set lm : ℕ := min (l true) (l false) with hlm
  have hlm2 : 2 ≤ lm := le_min (hl true) (hl false)
  set V : ℕ := lm ^ n with hV
  have hV1 : 1 ≤ V := Nat.one_le_pow _ _ (by omega)
  have hexM : ∃ M, V < v (M + 1) := by
    refine ⟨V, ?_⟩
    have := hvge (V + 1); omega
  set M := Nat.find hexM with hMdef
  have hMspec : V < v (M + 1) := Nat.find_spec hexM
  have hMle : ∀ i, 1 ≤ i → i ≤ M → v i ≤ V := by
    intro i hi hiM
    have := Nat.find_min hexM (show i - 1 < M by omega)
    have e : i - 1 + 1 = i := by omega
    rw [e] at this
    omega
  have hcount : M ≤ (marks (α true) n).card + (marks (α false) n).card := by
    have hmem : ∀ i ∈ Icc 1 M, kk i ∈ marks (α (bt i)) n := by
      intro i hi
      rw [mem_Icc] at hi
      have h1 := hmk i hi.1
      have h2' : l (bt i) ^ kk i ≤ l (bt i) ^ n := by
        rw [← hvk i hi.1]
        refine le_trans (hMle i hi.1 hi.2) (Nat.pow_le_pow_left ?_ n)
        cases bt i
        · exact min_le_right _ _
        · exact min_le_left _ _
      have h4 : kk i ≤ n := (Nat.pow_le_pow_iff_right (by have := hl (bt i); omega)).1 h2'
      unfold marks
      rw [mem_filter, mem_Icc]
      exact ⟨⟨h1.1, h4⟩, h1.2⟩
    have hsplit : (Icc 1 M).card = ((Icc 1 M).filter (fun i => bt i = true)).card
        + ((Icc 1 M).filter (fun i => ¬ bt i = true)).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hpart : ∀ t : Bool, ((Icc 1 M).filter (fun i => bt i = t)).card ≤ (marks (α t) n).card := by
      intro t
      refine Finset.card_le_card_of_injOn kk (fun i hi => ?_) (fun i hi j hj hij => ?_)
      · rw [mem_coe, mem_filter] at hi
        rw [mem_coe, ← hi.2]
        exact hmem i hi.1
      · rw [mem_coe, mem_filter, mem_Icc] at hi hj
        have h1 := hvk i hi.1.1
        have h2' := hvk j hj.1.1
        rw [hi.2, hij] at h1
        rw [hj.2] at h2'
        exact hvmono.injective (h1.trans h2'.symm)
    have h1 := hpart true
    have h2' := hpart false
    have e : (Icc 1 M).filter (fun i => ¬ bt i = true) = (Icc 1 M).filter (fun i => bt i = false) := by
      refine filter_congr fun i _ => ?_
      cases bt i <;> simp
    rw [Nat.card_Icc, e] at hsplit
    omega
  -- the inequality
  have hloglam : 0 < log lam := log_pos hlam1
  have hlmR : (1 : ℝ) < lm := by exact_mod_cast (show 1 < lm by omega)
  have hloglm : 0 < log (lm : ℝ) := log_pos hlmR
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hzV : (n : ℝ) * log lm < zz (M + 1) := by
    have h1 : (V : ℝ) < v (M + 1) := by exact_mod_cast hMspec
    have h2' := log_lt_log (by exact_mod_cast (show 0 < V by omega)) h1
    rw [hV, Nat.cast_pow, log_pow] at h2'
    exact h2'
  have hfinal : log n / log lam - (-(log (log lm) / log lam) + log W / log lam + 4) ≤ (M : ℝ) := by
    have hlogn : 0 ≤ log (n : ℝ) := log_nonneg hnR
    have key : log n + log (log lm) - log W ≤ ((M : ℝ) + 4) * log lam := by
      rcases le_or_gt J (M + 1) with hJM | hJM
      · have h1 := lt_of_lt_of_le hzV (hgrow (M + 1) hJM)
        have h2' := log_lt_log (mul_pos (by linarith) hloglm) h1
        rw [log_mul (by linarith : (n : ℝ) ≠ 0) hloglm.ne',
          log_mul (pow_pos (by linarith : (0 : ℝ) < lam) _).ne' hWpos.ne', log_pow] at h2'
        have h4 : (((M + 1 + 2 : ℕ)) : ℝ) ≤ (M : ℝ) + 4 := by push_cast; linarith
        have h5 := mul_le_mul_of_nonneg_right h4 hloglam.le
        linarith
      · -- fewer marks than the first index beyond the threshold
        have h1 : zz (M + 1) ≤ zz (J + 1) := hzzmono (by omega)
        have h2' : zz (J + 1) ≤ W := le_trans (hwz J) hwJ
        have h3' := lt_of_lt_of_le hzV (le_trans h1 h2')
        have h4 := log_lt_log (mul_pos (by linarith) hloglm) h3'
        rw [log_mul (by linarith : (n : ℝ) ≠ 0) hloglm.ne'] at h4
        have h5 : 0 ≤ ((M : ℝ) + 4) * log lam := mul_nonneg (by positivity) hloglam.le
        linarith
    have e : log n / log lam - (-(log (log lm) / log lam) + log W / log lam + 4)
        = (log n + log (log lm) - log W) / log lam - 4 := by ring
    rw [e, sub_le_iff_le_add, div_le_iff₀ hloglam]
    exact key
  have hcast : (M : ℝ) ≤ (((marks (α true) n).card + (marks (α false) n).card : ℕ) : ℝ) := by
    exact_mod_cast hcount
  exact le_trans hfinal hcast

/-! ## Digit changes and non-zero digits -/

/-- The statement for the digit changes. -/
theorem beyond_golden_DC (hM : Matveev) {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hco : Nat.Coprime p q) :
    ∃ lam : ℝ, 1 < lam ∧ lam < goldenRatio ∧ ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ ξ : ℝ, Irrational ξ →
      (∀ z : ℤ, δ ≤ |ξ - z / (((p : ℝ) - 1) * ((q : ℝ) - 1))|) → ∀ n : ℕ, 1 ≤ n →
      log n / log lam - C ≤ (DC p ξ n : ℝ) + DC q ξ n := by
  set l : Bool → ℕ := fun t => if t then p else q with hl
  have hl2 : ∀ t, 2 ≤ l t := by
    intro t; cases t
    · exact hq
    · exact hp
  obtain ⟨lam, h1, h2, h⟩ := beyond_golden hM l hl2 hco
  refine ⟨lam, h1, h2, fun δ hδ => ?_⟩
  obtain ⟨C, hC⟩ := h δ hδ
  refine ⟨C, fun ξ hξ hdist n hn => ?_⟩
  have := hC ξ hξ hdist (fun t => alphaDC (l t) ξ) (fun t => approxDC (hl2 t) ξ) n hn
  have e1 : (marks (alphaDC (l true) ξ) n).card = DC p ξ n := card_marks_DC hp ξ n
  have e2 : (marks (alphaDC (l false) ξ) n).card = DC q ξ n := card_marks_DC hq ξ n
  rw [e1, e2, Nat.cast_add] at this
  exact this

/-- The statement for the non-zero digits. -/
theorem beyond_golden_NZ (hM : Matveev) {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hco : Nat.Coprime p q) :
    ∃ lam : ℝ, 1 < lam ∧ lam < goldenRatio ∧ ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ ξ : ℝ, Irrational ξ →
      (∀ z : ℤ, δ ≤ |ξ - z / (((p : ℝ) - 1) * ((q : ℝ) - 1))|) → ∀ n : ℕ, 1 ≤ n →
      log n / log lam - C ≤ (NZ p ξ n : ℝ) + NZ q ξ n := by
  set l : Bool → ℕ := fun t => if t then p else q with hl
  have hl2 : ∀ t, 2 ≤ l t := by
    intro t; cases t
    · exact hq
    · exact hp
  obtain ⟨lam, h1, h2, h⟩ := beyond_golden hM l hl2 hco
  refine ⟨lam, h1, h2, fun δ hδ => ?_⟩
  obtain ⟨C, hC⟩ := h δ hδ
  refine ⟨C, fun ξ hξ hdist n hn => ?_⟩
  have := hC ξ hξ hdist (fun t => alphaNZ (l t) ξ) (fun t => approxNZ (hl2 t) ξ) n hn
  have e1 : (marks (alphaNZ (l true) ξ) n).card = NZ p ξ n := card_marks_NZ hp ξ n
  have e2 : (marks (alphaNZ (l false) ξ) n).card = NZ q ξ n := card_marks_NZ hq ξ n
  rw [e1, e2, Nat.cast_add] at this
  exact this

end TwoPrimesBeyondGolden
