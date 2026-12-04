import LeanCheck.TwoPrimesNoCommonPrime

/-!
# TwoPrimes: when the ratio is exact

Bases `l t >= 2` with no prime dividing all of them.

* `multiples_near`: if the points `t x`, `1 <= t <= K`, miss an arc, then `x` is close to a fraction with a
  bounded denominator.
* `residual_of_split`: if the bases are divided into two sets `A`, `B`, each with a common prime, and
  `R < lam A + lam B`, then outside a set of the first category there are arbitrarily large `Y` with
  `(Y, R Y]` empty.  The three term case of Evertse's theorem is the **hypothesis** `EvertseCor1`.

The tree statements which go with these are in `TwoPrimesExactTree`.
-/

namespace TwoPrimesExactRatio

open Finset Real Filter TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesSUnit

/-! ## The arithmetic at the end of the estimate -/

lemma log_four_le : log (4 : ℝ) ≤ 3 :=
  le_trans (log_le_sub_one_of_pos (by norm_num)) (by norm_num)

lemma log_eight_le : log (8 : ℝ) ≤ 7 :=
  le_trans (log_le_sub_one_of_pos (by norm_num)) (by norm_num)

lemma log_two_le : log (2 : ℝ) ≤ 1 :=
  le_trans (log_le_sub_one_of_pos (by norm_num)) (by norm_num)

lemma log_quot_le {n G ε K W : ℝ} (hn : 0 < n) (hG : 0 < G) (hε : 0 < ε) (hK : 0 < K) (hW : 0 < W)
    (h : W ≤ n * G / (ε * K)) : log W ≤ log n + log G + |log ε| - log K := by
  have h1 := log_le_log hW h
  rw [log_div (mul_pos hn hG).ne' (mul_pos hε hK).ne', log_mul hn.ne' hG.ne',
    log_mul hε.ne' hK.ne'] at h1
  have h2 := neg_le_abs (log ε)
  linarith

lemma log_half_le {E K : ℝ} (hE : 0 < E) (h : E / 2 ≤ K) : log E - log 2 ≤ log K := by
  have h1 := log_le_log (half_pos hE) h
  rwa [log_div hE.ne' two_ne_zero] at h1

lemma one_le_of_half {E K : ℝ} (hE : 2 ≤ E) (h : E / 2 ≤ K) : 1 ≤ K := by linarith

lemma sum_small {d u ρ R Y : ℝ} (hd : 0 ≤ 1 - d) (h : u ≤ ρ * Y) (e : (1 - d) * ρ = (ρ - R) / 2) :
    (1 - d) * u ≤ (ρ - R) * Y / 2 := by
  refine le_trans (mul_le_mul_of_nonneg_left h hd) (le_of_eq ?_)
  rw [← mul_assoc, e]; ring

lemma closing (d a1 a2 a3 lg lh lc lK lE lQ lC A T CA CB L4 L8 L2 : ℝ) (hd0 : 0 < d) (hd1 : d < 1)
    (hbase : a1 + lh ≤ lc + 1 / d * (a3 + (a1 + a2))) (hlc0 : 0 ≤ lc) (hlc : lc ≤ lC) (ha3 : a3 ≤ lQ)
    (ha1 : a1 ≤ L4 + lg + A - lK) (ha2 : a2 ≤ L8 + lh + A - lK)
    (hKlog : lE - L2 ≤ lK) (hK0 : 0 ≤ lK) (hL4 : L4 ≤ 3) (hL8 : L8 ≤ 7) (hL2 : L2 ≤ 1) (hA : 0 ≤ A)
    (hsum : (1 - d) * (lg + lh) ≤ T) (hE : 2 * T - CA - CB ≤ lE) :
    T ≤ CA + CB + lC + lQ + 11 + 2 * A := by
  have h1 := mul_le_mul_of_nonneg_left hbase hd0.le
  have e : d * (lc + 1 / d * (a3 + (a1 + a2))) = d * lc + (a3 + (a1 + a2)) := by
    field_simp
  rw [e] at h1
  have hd2 : 0 ≤ 1 - d := by linarith
  have h2 : (1 - d) * a1 ≤ (1 - d) * (lg + (3 + A)) :=
    mul_le_mul_of_nonneg_left (by linarith) hd2
  have h3 : (1 - d) * (3 + A) ≤ 1 * (3 + A) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h4 : d * lc ≤ 1 * lc := mul_le_mul_of_nonneg_right hd1.le hlc0
  have e1 : (1 - d) * a1 = a1 - d * a1 := by ring
  have e2 : (1 - d) * (lg + (3 + A)) = (1 - d) * lg + (1 - d) * (3 + A) := by ring
  have e3 : d * (a1 + lh) = d * a1 + d * lh := by ring
  have e4 : (1 - d) * (lg + lh) = (1 - d) * lg + lh - d * lh := by ring
  linarith

lemma large_contra {T CA CB lC lQ A Q S M0 : ℝ}
    (h : T ≤ CA + CB + lC + lQ + 11 + 2 * A) (hM : 2 * (M0 + CA + CB + 10) ≤ T)
    (hM0 : M0 = CA + CB + 40 * (A + 3) + 4 * (lC + lQ) + Q + S)
    (hCA : 0 ≤ CA) (hCB : 0 ≤ CB) (hA : 0 ≤ A) (hQ : 0 ≤ lQ) (hC : 0 ≤ lC) (hQ0 : 0 ≤ Q)
    (hS : 0 ≤ S) : False := by
  linarith

/-! ## The multiples of a real number -/

/-- If no `t x`, `1 <= t <= K`, is within `ε / 2` of `y` modulo one, then `x` is close to a fraction with a
bounded denominator. -/
lemma multiples_near (x y ε K : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hK : 16 / ε ^ 2 ≤ K)
    (hmiss : ∀ t : ℕ, 1 ≤ t → (t : ℝ) ≤ K → ∀ m : ℤ, ε / 2 ≤ |(t : ℝ) * x - m - y|) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 4 / ε ∧ ∃ w : ℤ, |(q : ℝ) * x - w| ≤ 4 / (ε * K) := by
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have h16 : 16 ≤ K * ε ^ 2 := by rwa [div_le_iff₀ hε2] at hK
  have hKpos : 0 < K := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hε2.le
    linarith
  have hεK : 16 ≤ ε * K * ε := by
    have e : ε * K * ε = K * ε ^ 2 := by ring
    rw [e]; exact h16
  have hεK4 : 4 ≤ ε * K / 4 := by
    have h1 : ε * K * ε ≤ ε * K * 1 :=
      mul_le_mul_of_nonneg_left hε1.le (mul_pos hε hKpos).le
    linarith
  set N : ℕ := ⌊ε * K / 4⌋₊ with hN
  have hN0 : 0 < N := Nat.floor_pos.2 (by linarith)
  have hNle : (N : ℝ) ≤ ε * K / 4 := Nat.floor_le (by linarith)
  have hNlt : ε * K / 4 < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨f, hf, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le x hN0
  set q : ℕ := f.den with hq
  have hq0 : 0 < q := f.den_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hNp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hfx : (f : ℝ) = (f.num : ℝ) / (q : ℝ) := by
    rw [hq]; exact Rat.cast_def f
  have hθ : |(q : ℝ) * x - f.num| ≤ 1 / ((N : ℝ) + 1) := by
    have e : (q : ℝ) * x - f.num = (q : ℝ) * (x - f) := by
      rw [hfx]; field_simp
    rw [e, abs_mul, abs_of_pos hqR]
    have h1 := mul_le_mul_of_nonneg_left hf hqR.le
    refine le_trans h1 (le_of_eq ?_)
    field_simp
  have hbound : 1 / ((N : ℝ) + 1) ≤ 4 / (ε * K) := by
    rw [div_le_div_iff₀ hNp (mul_pos hε hKpos)]
    linarith
  have hsmall : 4 / (ε * K) ≤ ε / 4 := by
    rw [div_le_div_iff₀ (mul_pos hε hKpos) (by norm_num : (0 : ℝ) < 4)]
    linarith
  refine ⟨q, hq0, ?_, f.num, le_trans hθ hbound⟩
  by_contra hbig
  rw [not_le, div_lt_iff₀ hε] at hbig
  -- the multiple of `1 / q` nearest to `y`
  set j : ℤ := round (y * q) with hj
  have hjy : |y * q - j| ≤ 1 / 2 := abs_sub_round _
  -- the `t` in `[1, q]` with `t * num = j` modulo `q`
  have hcop : IsCoprime f.num (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact f.reduced
  obtain ⟨u, v, huv⟩ := hcop
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq0
  set r : ℤ := (j * u - 1) % q with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hqz.ne'
  have hr1 : r < q := Int.emod_lt_of_pos _ hqz
  set t : ℕ := (r + 1).toNat with ht
  have htz : (t : ℤ) = r + 1 := by rw [ht]; exact Int.toNat_of_nonneg (by omega)
  have ht1 : 1 ≤ t := by omega
  have htq : t ≤ q := by omega
  have htqR : (t : ℝ) ≤ q := by exact_mod_cast htq
  have hqN : (q : ℝ) ≤ N := by exact_mod_cast hden
  have htK : (t : ℝ) ≤ K := by
    have h1 : ε * K / 4 ≤ K := by
      have := mul_le_mul_of_nonneg_right hε1.le hKpos.le
      linarith
    linarith
  -- `t * num - j` is a multiple of `q`
  have hmod : ∃ m : ℤ, (t : ℤ) * f.num = j + m * q := by
    have h1 := Int.emod_add_mul_ediv (j * u - 1) q
    rw [← hr] at h1
    refine ⟨-(j * v) - ((j * u - 1) / q) * f.num, ?_⟩
    have h2 : (t : ℤ) = j * u - q * ((j * u - 1) / q) := by rw [htz]; omega
    rw [h2]
    linear_combination j * huv
  obtain ⟨m, hm⟩ := hmod
  have hmR : (t : ℝ) * f.num = j + m * q := by exact_mod_cast hm
  have h1 := hmiss t ht1 htK m
  have e : (t : ℝ) * x - m - y
      = (t : ℝ) * ((q : ℝ) * x - f.num) / q + ((j : ℝ) - y * q) / q := by
    have e1 : (t : ℝ) * ((q : ℝ) * x - f.num) = (t : ℝ) * x * q - (j + m * q) := by
      rw [← hmR]; ring
    rw [e1]
    field_simp
    ring
  have h2 : |(t : ℝ) * ((q : ℝ) * x - f.num) / q| ≤ ε / 4 := by
    rw [abs_div, abs_mul, Nat.abs_cast, abs_of_pos hqR, div_le_iff₀ hqR]
    calc (t : ℝ) * |(q : ℝ) * x - f.num| ≤ (q : ℝ) * (ε / 4) :=
          mul_le_mul htqR (le_trans hθ (le_trans hbound hsmall)) (abs_nonneg _) hqR.le
      _ = ε / 4 * q := by ring
  have h3 : |((j : ℝ) - y * q) / q| < ε / 8 := by
    rw [abs_div, abs_of_pos hqR, div_lt_iff₀ hqR, abs_sub_comm]
    refine lt_of_le_of_lt hjy ?_
    linarith
  rw [e] at h1
  have h4 := abs_add_le ((t : ℝ) * ((q : ℝ) * x - f.num) / q) (((j : ℝ) - y * q) / q)
  linarith

/-! ## A split into two sets with a common prime -/

variable {s : ℕ}

/-- The least of `v_r(l i) / log (l i)` over `A`. -/
noncomputable def expoF (l : Fin s → ℕ) (A : Finset (Fin s)) (hA : A.Nonempty) (r : ℕ) : ℝ :=
  A.inf' hA fun i => ((l i).factorization r : ℝ) / log (l i)

/-- The number `λ(A)`. -/
noncomputable def lam (l : Fin s → ℕ) (A : Finset (Fin s)) (hA : A.Nonempty) : ℝ :=
  ∑ r ∈ primes l, expoF l A hA r * log r

lemma prime_mem_primes {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) {r : ℕ} (hr : r.Prime) {i : Fin s}
    (h : r ∣ l i) : r ∈ primes l := by
  have hprod : (∏ i, l i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by have := hl i; omega
  rw [primes, Nat.mem_primeFactors]
  exact ⟨hr, h.trans (dvd_prod_of_mem l (mem_univ i)), hprod⟩

lemma expoF_nonneg {l : Fin s → ℕ} (A : Finset (Fin s)) (hA : A.Nonempty) (r : ℕ) :
    0 ≤ expoF l A hA r :=
  le_inf' _ _ fun _ _ => div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)

lemma lam_pos {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) (A : Finset (Fin s)) (hA : A.Nonempty) {r : ℕ}
    (hr : r.Prime) (hdvd : ∀ i ∈ A, r ∣ l i) : 0 < lam l A hA := by
  obtain ⟨i0, hi0⟩ := hA
  have hmem := prime_mem_primes hl hr (hdvd i0 hi0)
  have hlog : 0 < log (r : ℝ) := log_pos (by exact_mod_cast hr.one_lt)
  refine sum_pos' (fun r' hr' => mul_nonneg (expoF_nonneg A _ r') (log_natCast_nonneg _))
    ⟨r, hmem, mul_pos ?_ hlog⟩
  refine (Finset.lt_inf'_iff _).2 fun i hi => ?_
  have hL : 0 < log (l i) := log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
  have h1 : 0 < (l i).factorization r :=
    hr.factorization_pos_of_dvd (by have := hl i; omega) (hdvd i hi)
  exact div_pos (by exact_mod_cast h1) hL

/-- The greatest common divisor of the powers `l i ^ ⌊Y / log (l i)⌋`, `i ∈ A`. -/
noncomputable def gcdA (l : Fin s → ℕ) (A : Finset (Fin s)) (Y : ℝ) : ℕ :=
  A.gcd fun i => l i ^ ⌊Y / log (l i)⌋₊

lemma gcdA_pos {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) (A : Finset (Fin s)) (hA : A.Nonempty) (Y : ℝ) :
    0 < gcdA l A Y := by
  obtain ⟨i, hi⟩ := hA
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [gcdA, Finset.gcd_eq_zero_iff] at h
  exact (pow_ne_zero _ (show l i ≠ 0 by have := hl i; omega)) (h i hi)

lemma gcdA_dvd (l : Fin s → ℕ) (A : Finset (Fin s)) (Y : ℝ) {i : Fin s} (hi : i ∈ A) :
    gcdA l A Y ∣ l i ^ ⌊Y / log (l i)⌋₊ := Finset.gcd_dvd hi

lemma primeFactors_gcdA {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) (A : Finset (Fin s)) (hA : A.Nonempty)
    (Y : ℝ) : (gcdA l A Y).primeFactors ⊆ primes l := by
  intro r hr
  rw [Nat.mem_primeFactors] at hr
  obtain ⟨i, hi⟩ := hA
  exact prime_mem_primes hl hr.1 (hr.1.dvd_of_dvd_pow (hr.2.1.trans (gcdA_dvd l A Y hi)))

/-- `log` of the greatest common divisor is `λ(A) Y` up to a constant. -/
lemma log_gcdA {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) (A : Finset (Fin s)) (hA : A.Nonempty) :
    ∃ C : ℝ, ∀ Y : ℝ, 0 ≤ Y →
      lam l A hA * Y - C ≤ log (gcdA l A Y) ∧ log (gcdA l A Y) ≤ lam l A hA * Y := by
  refine ⟨∑ r ∈ primes l, (∑ i, ((l i).factorization r : ℝ)) * log r, fun Y hY => ?_⟩
  have hg0 : gcdA l A Y ≠ 0 := (gcdA_pos hl A hA Y).ne'
  have hlog : ∀ i, 0 < log (l i) := fun i =>
    log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
  have hsupp : (gcdA l A Y).factorization.support ⊆ primes l := by
    rw [Nat.support_factorization]; exact primeFactors_gcdA hl A hA Y
  have hsum : log (gcdA l A Y)
      = ∑ r ∈ primes l, ((gcdA l A Y).factorization r : ℝ) * log r := by
    rw [log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ hsupp _ (fun r _ => by simp)]
  have hfacup : ∀ r, ∀ i ∈ A,
      (gcdA l A Y).factorization r ≤ ⌊Y / log (l i)⌋₊ * (l i).factorization r := by
    intro r i hi
    have hne : l i ^ ⌊Y / log (l i)⌋₊ ≠ 0 := pow_ne_zero _ (by have := hl i; omega)
    have h1 := (Nat.factorization_le_iff_dvd hg0 hne).2 (gcdA_dvd l A Y hi) r
    rwa [Nat.factorization_pow] at h1
  have hfaclow : ∀ r : ℕ, r.Prime → ∃ i ∈ A,
      ⌊Y / log (l i)⌋₊ * (l i).factorization r ≤ (gcdA l A Y).factorization r := by
    intro r hr
    obtain ⟨i, hi, he⟩ := exists_mem_eq_inf' hA fun i => ⌊Y / log (l i)⌋₊ * (l i).factorization r
    refine ⟨i, hi, (hr.pow_dvd_iff_le_factorization hg0).1 ?_⟩
    refine Finset.dvd_gcd fun j hj => ?_
    have hne : l j ^ ⌊Y / log (l j)⌋₊ ≠ 0 := pow_ne_zero _ (by have := hl j; omega)
    refine (hr.pow_dvd_iff_le_factorization hne).2 ?_
    rw [Nat.factorization_pow, ← he]
    exact inf'_le (fun i => ⌊Y / log (l i)⌋₊ * (l i).factorization r) hj
  have hlow : ∀ r ∈ primes l, expoF l A hA r * Y - ∑ i, ((l i).factorization r : ℝ)
      ≤ ((gcdA l A Y).factorization r : ℝ) := by
    intro r hr
    obtain ⟨i, hi, he⟩ := hfaclow r (Nat.prime_of_mem_primeFactors hr)
    have he' : (⌊Y / log (l i)⌋₊ : ℝ) * ((l i).factorization r : ℝ)
        ≤ ((gcdA l A Y).factorization r : ℝ) := by exact_mod_cast he
    have h1 : expoF l A hA r ≤ ((l i).factorization r : ℝ) / log (l i) :=
      inf'_le (fun i => ((l i).factorization r : ℝ) / log (l i)) hi
    have h2 := mul_le_mul_of_nonneg_right h1 hY
    have h3 : Y / log (l i) - 1 ≤ (⌊Y / log (l i)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (Y / log (l i))
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) ((l i).factorization r))
    have h5 : ((l i).factorization r : ℝ) ≤ ∑ i, ((l i).factorization r : ℝ) :=
      single_le_sum (f := fun i => ((l i).factorization r : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (mem_univ i)
    have e : (Y / log (l i) - 1) * ((l i).factorization r : ℝ)
        = ((l i).factorization r : ℝ) / log (l i) * Y - ((l i).factorization r : ℝ) := by ring
    linarith
  have hup : ∀ r ∈ primes l, ((gcdA l A Y).factorization r : ℝ) ≤ expoF l A hA r * Y := by
    intro r _
    obtain ⟨i, hi, he⟩ := exists_mem_eq_inf' hA fun i => ((l i).factorization r : ℝ) / log (l i)
    have e0 : expoF l A hA r = ((l i).factorization r : ℝ) / log (l i) := he
    rw [e0]
    have h2 : ((gcdA l A Y).factorization r : ℝ)
        ≤ (⌊Y / log (l i)⌋₊ : ℝ) * ((l i).factorization r : ℝ) := by
      exact_mod_cast hfacup r i hi
    have h3 : (⌊Y / log (l i)⌋₊ : ℝ) ≤ Y / log (l i) := Nat.floor_le (div_nonneg hY (hlog i).le)
    refine le_trans h2 (le_trans (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)) (le_of_eq ?_))
    ring
  rw [hsum, lam, sum_mul]
  refine ⟨?_, sum_le_sum fun r hr => ?_⟩
  · rw [sub_le_iff_le_add, ← sum_add_distrib]
    refine sum_le_sum fun r hr => ?_
    have h1 := mul_le_mul_of_nonneg_right (hlow r hr) (log_natCast_nonneg r)
    rw [sub_mul] at h1
    have e : expoF l A hA r * log r * Y = expoF l A hA r * Y * log r := by ring
    linarith
  · have h1 := mul_le_mul_of_nonneg_right (hup r hr) (log_natCast_nonneg r)
    have e : expoF l A hA r * log r * Y = expoF l A hA r * Y * log r := by ring
    linarith

/-- The interval `(Y, Z]` of positions is empty for `ξ`. -/
def Empty (l : Fin s → ℕ) (ξ Y Z : ℝ) : Prop :=
  ∀ (i : Fin s) (k : ℕ), Y < (k : ℝ) * log (l i) → (k : ℝ) * log (l i) ≤ Z →
    digit (l i) ξ k = 0 ∧ digit (l i) ξ (k + 1) = 0

set_option maxHeartbeats 1000000 in
-- the estimate with Evertse's theorem
/-- For all large `Y` the points of the form needed are dense. -/
lemma dense_points {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) (hE : EvertseCor1 (primes l))
    (A B : Finset (Fin s)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hco : ∀ r : ℕ, r.Prime → ∃ i, ¬ r ∣ l i) (hAB : A ∪ B = univ)
    {rA rB : ℕ} (hrA : rA.Prime) (hdA : ∀ i ∈ A, rA ∣ l i) (hrB : rB.Prime) (hdB : ∀ i ∈ B, rB ∣ l i)
    {R : ℝ} (hR0 : 0 < R) (hR : R < lam l A hA + lam l B hB) (a b : ℝ) (hab : a < b) (Y0 : ℝ) :
    ∃ Y : ℝ, Y0 ≤ Y ∧ ∃ β γ : ℚ, a < β ∧ (β : ℝ) < b ∧ (γ : ℝ) < β ∧ (β : ℝ) - γ ≤ exp (-(R * Y)) ∧
      InLat (gcdA l A Y) β ∧ InLat (gcdA l B Y) γ := by
  have hS : ∀ r ∈ primes l, r.Prime := fun r hr => Nat.prime_of_mem_primeFactors hr
  obtain ⟨ρ, hρ⟩ : ∃ v : ℝ, v = lam l A hA + lam l B hB := ⟨_, rfl⟩
  have hlA : 0 < lam l A hA := lam_pos hl A hA hrA hdA
  have hlB : 0 < lam l B hB := lam_pos hl B hB hrB hdB
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨CA, hCA⟩ := log_gcdA hl A hA
  obtain ⟨CB, hCB⟩ := log_gcdA hl B hB
  -- the arc
  obtain ⟨ε, hε⟩ : ∃ v : ℝ, v = min (b - a) (1 / 2) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact lt_min (sub_pos.2 hab) (by norm_num)
  have hε1 : ε < 1 := by rw [hε]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hεab : ε ≤ b - a := by rw [hε]; exact min_le_left _ _
  obtain ⟨y, hy⟩ : ∃ v : ℝ, v = (a + b) / 2 := ⟨_, rfl⟩
  -- the exponent
  obtain ⟨d, hd⟩ : ∃ v : ℝ, v = (1 + R / ρ) / 2 := ⟨_, rfl⟩
  have hRρ : R / ρ < 1 := (div_lt_one hρ0).2 (by rw [hρ]; exact hR)
  have hRρ0 : 0 < R / ρ := div_pos hR0 hρ0
  have hd0 : 0 < d := by rw [hd]; linarith
  have hd1 : d < 1 := by rw [hd]; linarith
  have hdρ : (1 - d) * ρ = (ρ - R) / 2 := by
    have e : R / ρ * ρ = R := div_mul_cancel₀ _ hρ0.ne'
    rw [hd]
    linear_combination (-1 / 2 : ℝ) * e
  obtain ⟨CE, hCE1, hCE⟩ := sum_bound hS hE 3 hd0 hd1
  obtain ⟨Q, hQ⟩ : ∃ v : ℝ, v = 4 / ε := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by
    rw [hQ, le_div_iff₀ hε0]; linarith
  -- how large `Y` must be
  have hbig : ∀ M : ℝ, ∃ Y : ℝ, Y0 ≤ Y ∧ 0 ≤ Y ∧ M ≤ (ρ - R) * Y / 2 ∧ M ≤ lam l A hA * Y ∧
      M ≤ lam l B hB * Y := by
    intro M
    have hm : 0 < min (min ((ρ - R) / 2) (lam l A hA)) (lam l B hB) :=
      lt_min (lt_min (by linarith) hlA) hlB
    set m := min (min ((ρ - R) / 2) (lam l A hA)) (lam l B hB) with hmd
    refine ⟨max (max Y0 0) (|M| / m), le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
    set Y := max (max Y0 0) (|M| / m) with hYd
    have hY0' : 0 ≤ Y := le_trans (le_max_right _ _) (le_max_left _ _)
    have h1 : |M| ≤ m * Y := by
      have h2 : |M| / m ≤ Y := le_max_right _ _
      rw [div_le_iff₀ hm] at h2
      linarith
    have h3 : M ≤ m * Y := le_trans (le_abs_self _) h1
    have m1 : m ≤ (ρ - R) / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have m2 : m ≤ lam l A hA := le_trans (min_le_left _ _) (min_le_right _ _)
    have m3 : m ≤ lam l B hB := min_le_right _ _
    refine ⟨?_, le_trans h3 (mul_le_mul_of_nonneg_right m2 hY0'),
      le_trans h3 (mul_le_mul_of_nonneg_right m3 hY0')⟩
    have := mul_le_mul_of_nonneg_right m1 hY0'
    linarith
  -- a bound which holds for all the constants used
  obtain ⟨M0, hM0⟩ : ∃ v : ℝ, v = CA + CB + 40 * (|log ε| + 3) + 4 * (log (CE + 1) + log (Q + 1)) + Q + 100 / ε ^ 2
    := ⟨_, rfl⟩
  obtain ⟨Y, hYY0, hY, hM1, hMA, hMB⟩ := hbig (2 * (M0 + CA + CB + 10))
  refine ⟨Y, hYY0, ?_⟩
  obtain ⟨g, hg⟩ : ∃ v : ℕ, v = gcdA l A Y := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ v : ℕ, v = gcdA l B Y := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; exact gcdA_pos hl A hA Y
  have hh0 : 0 < h := by rw [hh]; exact gcdA_pos hl B hB Y
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg0
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh0
  have hCA0 : 0 ≤ CA := by
    have h1 := hCA 0 le_rfl
    linarith [h1.1, h1.2]
  have hCB0 : 0 ≤ CB := by
    have h1 := hCB 0 le_rfl
    linarith [h1.1, h1.2]
  have hlogCE : 0 ≤ log (CE + 1) := log_nonneg (by linarith)
  have hlogQ : 0 ≤ log (Q + 1) := log_nonneg (by linarith)
  have h100 : 0 < 100 / ε ^ 2 := div_pos (by norm_num) (pow_pos hε0 2)
  have habs := abs_nonneg (log ε)
  have hM00 : 0 ≤ M0 := by rw [hM0]; positivity
  obtain ⟨hgl, hgu⟩ := hCA Y hY
  obtain ⟨hhl, hhu⟩ := hCB Y hY
  rw [← hg] at hgl hgu
  rw [← hh] at hhl hhu
  have hgbig : Q + 1 < (g : ℝ) := by
    have h1 : Q + 1 < log (g : ℝ) := by
      have : (0 : ℝ) ≤ 40 * (|log ε| + 3) := by positivity
      linarith
    exact lt_of_lt_of_le h1 (log_le_self hgR.le)
  have hhbig : Q + 1 < (h : ℝ) := by
    have h1 : Q + 1 < log (h : ℝ) := by
      have : (0 : ℝ) ≤ 40 * (|log ε| + 3) := by positivity
      linarith
    exact lt_of_lt_of_le h1 (log_le_self hhR.le)
  -- coprimality
  have hcop : Nat.Coprime g h := by
    by_contra hc
    obtain ⟨r, hr, hdvd⟩ := Nat.exists_prime_and_dvd hc
    obtain ⟨i, hi⟩ := hco r hr
    have h1 : r ∣ g := hdvd.trans (Nat.gcd_dvd_left _ _)
    have h2 : r ∣ h := hdvd.trans (Nat.gcd_dvd_right _ _)
    have hiAB : i ∈ A ∪ B := by rw [hAB]; exact mem_univ i
    rcases mem_union.1 hiAB with hiA | hiB
    · rw [hg] at h1; exact hi (hr.dvd_of_dvd_pow (h1.trans (gcdA_dvd l A Y hiA)))
    · rw [hh] at h2; exact hi (hr.dvd_of_dvd_pow (h2.trans (gcdA_dvd l B Y hiB)))
  -- the number of numerators
  obtain ⟨E, hEd⟩ : ∃ v : ℝ, v = (g : ℝ) * h * exp (-(R * Y)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hEd]; exact mul_pos (mul_pos hgR hhR) (exp_pos _)
  have hlogE : (ρ - R) * Y - CA - CB ≤ log E := by
    rw [hEd, log_mul (mul_pos hgR hhR).ne' (exp_pos _).ne', log_mul hgR.ne' hhR.ne', log_exp]
    have e : (ρ - R) * Y = lam l A hA * Y + lam l B hB * Y - R * Y := by rw [hρ]; ring
    linarith
  have hElog : 2 * (M0 + 10) ≤ log E := by
    have e : (ρ - R) * Y = 2 * ((ρ - R) * Y / 2) := by ring
    linarith
  obtain ⟨K, hK⟩ : ∃ v : ℕ, v = ⌊E⌋₊ := ⟨_, rfl⟩
  have hElarge : 100 / ε ^ 2 < E := by
    have h1 : 100 / ε ^ 2 < log E := by
      have : (0 : ℝ) ≤ 40 * (|log ε| + 3) := by positivity
      linarith
    exact lt_of_lt_of_le h1 (log_le_self hE0.le)
  have hE2 : 2 ≤ E := by
    have h1 : (2 : ℝ) ≤ 100 / ε ^ 2 := by
      rw [le_div_iff₀ (pow_pos hε0 2)]
      have := pow_le_one₀ (n := 2) hε0.le hε1.le
      linarith
    linarith
  have hKle : (K : ℝ) ≤ E := by rw [hK]; exact Nat.floor_le hE0.le
  have hKge : E / 2 ≤ (K : ℝ) := by
    have := Nat.lt_floor_add_one E
    rw [← hK] at this
    linarith
  have hK16 : 16 / ε ^ 2 ≤ (K : ℝ) := by
    have h1 : 16 / ε ^ 2 ≤ (100 / ε ^ 2) / 2 := by
      have e : (100 / ε ^ 2) / 2 = 50 / ε ^ 2 := by ring
      rw [e]
      exact div_le_div_of_nonneg_right (by norm_num) (pow_pos hε0 2).le
    linarith
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hKge
  -- the inverse
  obtain ⟨c, v0, hcv⟩ : ∃ c v : ℤ, c * (h : ℤ) + v * (g : ℤ) = 1 := by
    have h1 : IsCoprime (h : ℤ) (g : ℤ) := (Nat.isCoprime_iff_coprime.2 hcop.symm)
    obtain ⟨u, v, huv⟩ := h1
    exact ⟨u, v, huv⟩
  obtain ⟨x, hx⟩ : ∃ v : ℝ, v = (c : ℝ) / g := ⟨_, rfl⟩
  -- some multiple of `x` is near `y`
  have hhit : ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ K ∧ ∃ m : ℤ, |(t : ℝ) * x - m - y| < ε / 2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨q, hq1, hqQ, w, hw⟩ := multiples_near x y ε K hε0 hε1 hK16 hcon
    obtain ⟨W, hW⟩ : ∃ v : ℤ, v = (q : ℤ) * c - w * g := ⟨_, rfl⟩
    have hWx : (W : ℝ) = (g : ℝ) * ((q : ℝ) * x - w) := by
      rw [hW, hx]; push_cast; field_simp
    have hWle : |(W : ℝ)| ≤ 4 * g / (ε * K) := by
      rw [hWx, abs_mul, abs_of_pos hgR]
      refine le_trans (mul_le_mul_of_nonneg_left hw hgR.le) (le_of_eq ?_)
      ring
    obtain ⟨z, hz⟩ : ∃ v : ℤ, v = -((q : ℤ) * v0) - w * h := ⟨_, rfl⟩
    have hrel : W * (h : ℤ) - z * g - q = 0 := by
      rw [hW, hz]
      linear_combination (q : ℤ) * hcv
    have hqg : q < g := by
      have h1 : (q : ℝ) < g := by rw [← hQ] at hqQ; linarith
      exact_mod_cast h1
    have hqh : q < h := by
      have h1 : (q : ℝ) < h := by rw [← hQ] at hqQ; linarith
      exact_mod_cast h1
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hW0 : W ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_sub] at hrel
      have h1 : (g : ℤ) ∣ (q : ℤ) := ⟨-z, by linear_combination -hrel⟩
      have h2 : g ∣ q := by exact_mod_cast h1
      have h3 := Nat.le_of_dvd (by omega) h2
      omega
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, zero_mul, sub_zero] at hrel
      have h1 : (h : ℤ) ∣ (q : ℤ) := ⟨W, by linear_combination -hrel⟩
      have h2 : h ∣ q := by exact_mod_cast h1
      have h3 := Nat.le_of_dvd (by omega) h2
      omega
    -- size of `z`
    have hW1 : (1 : ℝ) ≤ |(W : ℝ)| := by exact_mod_cast Int.one_le_abs hW0
    have hzle : |(z : ℝ)| ≤ 8 * h / (ε * K) := by
      have hrelR : (W : ℝ) * h - z * g - q = 0 := by exact_mod_cast hrel
      have h1 : |(z : ℝ)| * g ≤ |(W : ℝ)| * h + q := by
        have e : (z : ℝ) * g = W * h - q := by linarith
        have h2 : |(z : ℝ)| * g = |(W : ℝ) * h - q| := by
          rw [← e, abs_mul, abs_of_pos hgR]
        rw [h2]
        refine le_trans (abs_sub _ _) (le_of_eq ?_)
        rw [abs_mul, abs_of_pos hhR, Nat.abs_cast]
      have h3 : (q : ℝ) ≤ |(W : ℝ)| * h := by
        have h4 : (h : ℝ) ≤ |(W : ℝ)| * h := le_mul_of_one_le_left hhR.le hW1
        have h5 : (q : ℝ) ≤ h := by exact_mod_cast hqh.le
        linarith
      have h6 : |(z : ℝ)| * g ≤ 2 * (4 * g / (ε * K)) * h := by
        have h7 := mul_le_mul_of_nonneg_right hWle hhR.le
        linarith
      have h8 : |(z : ℝ)| * g ≤ (8 * h / (ε * K)) * g := by
        refine le_trans h6 (le_of_eq ?_)
        ring
      exact le_of_mul_le_mul_right h8 hgR
    -- Evertse
    obtain ⟨X, hX⟩ : ∃ v : Fin 3 → ℤ, v = ![W * h, -(z * g), -(q : ℤ)] := ⟨_, rfl⟩
    have hX0 : X 0 = W * h := by rw [hX]; rfl
    have hX1 : X 1 = -(z * g) := by rw [hX]; rfl
    have hX2 : X 2 = -(q : ℤ) := by rw [hX]; rfl
    have hXne : ∀ i, X i ≠ 0 := by
      intro i
      fin_cases i
      · show X 0 ≠ 0
        rw [hX0]
        exact mul_ne_zero hW0 (by exact_mod_cast hh0.ne')
      · show X 1 ≠ 0
        rw [hX1]
        exact neg_ne_zero.2 (mul_ne_zero hz0 (by exact_mod_cast hg0.ne'))
      · show X 2 ≠ 0
        rw [hX2]
        exact neg_ne_zero.2 hq0
    have hXsum : ∑ i, X i = 0 := by
      rw [Fin.sum_univ_three, hX0, hX1, hX2]
      linear_combination hrel
    have hXsub : ∀ U ⊆ (univ : Finset (Fin 3)), U.Nonempty → U ≠ univ → ∑ i ∈ U, X i ≠ 0 := by
      intro U _ hUne hU h0
      have hcard : U.card < 3 := by
        have h1 := card_lt_card (lt_of_le_of_ne (subset_univ U) hU)
        simpa using h1
      have hpos : 0 < U.card := card_pos.2 hUne
      have : U.card = 1 ∨ U.card = 2 := by omega
      rcases this with h1 | h2
      · obtain ⟨i, rfl⟩ := card_eq_one.1 h1
        rw [sum_singleton] at h0
        exact hXne i h0
      · have h3 : (univ \ U).card = 1 := by
          rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, h2]
        obtain ⟨i, hi⟩ := card_eq_one.1 h3
        have h4 := sum_sdiff (f := X) (subset_univ U)
        rw [hi, sum_singleton, h0, add_zero, hXsum] at h4
        exact hXne i h4
    have hmain := hCE (univ : Finset (Fin 3)) X 2 (mem_univ _) (by simp) (by simp) hXsum hXsub 0
      (mem_univ _)
    have hprod : ∏ k ∈ (univ : Finset (Fin 3)).erase 2, nuS (primes l) (X k)
        = nuS (primes l) (W * h) * nuS (primes l) (-(z * g)) := by
      have e : (univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
      rw [e, prod_pair (by decide), hX0, hX1]
    have hnuh : nuS (primes l) (h : ℤ) = 1 :=
      nuS_unit hS hh0.ne' (by rw [hh]; exact primeFactors_gcdA hl B hB Y)
    have hnug : nuS (primes l) (g : ℤ) = 1 :=
      nuS_unit hS hg0.ne' (by rw [hg]; exact primeFactors_gcdA hl A hA Y)
    have hnu1 : nuS (primes l) (W * h) ≤ |(W : ℝ)| := by
      rw [nuS_mul hS, hnuh, mul_one]; exact nuS_le_abs hS W
    have hnu2 : nuS (primes l) (-(z * g)) ≤ |(z : ℝ)| := by
      have e : -(z * (g : ℤ)) = (-z) * g := by ring
      rw [e, nuS_mul hS, hnug, mul_one]
      refine le_trans (nuS_le_abs hS (-z)) (le_of_eq ?_)
      push_cast
      rw [abs_neg]
    have hnu0 : ∀ a : ℤ, 0 ≤ nuS (primes l) a := fun a =>
      mul_nonneg (abs_nonneg _) (prod_nonneg fun r _ => by exact_mod_cast padicNorm.nonneg _)
    rw [hprod, hX0, hX2] at hmain
    have hlhs : |((W * h : ℤ) : ℝ)| = |(W : ℝ)| * h := by
      push_cast; rw [abs_mul, Nat.abs_cast]
    have hqabs : |((-(q : ℤ) : ℤ) : ℝ)| = q := by
      push_cast; rw [abs_neg, Nat.abs_cast]
    rw [hlhs, hqabs] at hmain
    -- logarithms
    have hWpos : (0 : ℝ) < |(W : ℝ)| := lt_of_lt_of_le one_pos hW1
    have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
    have hzpos : (0 : ℝ) < |(z : ℝ)| := lt_of_lt_of_le one_pos hz1
    have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hbase : |(W : ℝ)| * h ≤ CE * ((q : ℝ) * (|(W : ℝ)| * |(z : ℝ)|)) ^ (1 / d) := by
      refine le_trans hmain (mul_le_mul_of_nonneg_left ?_ (by linarith))
      refine Real.rpow_le_rpow (mul_nonneg hqR.le (mul_nonneg (hnu0 _) (hnu0 _))) ?_
        (div_nonneg zero_le_one hd0.le)
      exact mul_le_mul_of_nonneg_left (mul_le_mul hnu1 hnu2 (hnu0 _) (abs_nonneg _)) hqR.le
    have hlogbase := log_le_log (mul_pos hWpos hhR) hbase
    have hprodpos : 0 < (q : ℝ) * (|(W : ℝ)| * |(z : ℝ)|) := mul_pos hqR (mul_pos hWpos hzpos)
    rw [log_mul hWpos.ne' hhR.ne', log_mul (by linarith : CE ≠ 0)
      (Real.rpow_pos_of_pos hprodpos _).ne', Real.log_rpow hprodpos,
      log_mul hqR.ne' (mul_pos hWpos hzpos).ne', log_mul hWpos.ne' hzpos.ne'] at hlogbase
    obtain ⟨a1, ha1⟩ : ∃ v : ℝ, v = log |(W : ℝ)| := ⟨_, rfl⟩
    obtain ⟨a2, ha2⟩ : ∃ v : ℝ, v = log |(z : ℝ)| := ⟨_, rfl⟩
    obtain ⟨a3, ha3⟩ : ∃ v : ℝ, v = log (q : ℝ) := ⟨_, rfl⟩
    obtain ⟨lg, hlg⟩ : ∃ v : ℝ, v = log (g : ℝ) := ⟨_, rfl⟩
    obtain ⟨lh, hlh⟩ : ∃ v : ℝ, v = log (h : ℝ) := ⟨_, rfl⟩
    obtain ⟨lc, hlc⟩ : ∃ v : ℝ, v = log CE := ⟨_, rfl⟩
    obtain ⟨lK, hlK⟩ : ∃ v : ℝ, v = log (K : ℝ) := ⟨_, rfl⟩
    have hbase' : a1 + lh ≤ lc + 1 / d * (a3 + (a1 + a2)) := by
      rw [ha1, ha2, ha3, hlh, hlc]; exact hlogbase
    have hlc0 : 0 ≤ lc := by rw [hlc]; exact log_nonneg hCE1
    have hlcle : lc ≤ log (CE + 1) := by
      rw [hlc]
      exact log_le_log (lt_of_lt_of_le one_pos hCE1) (le_add_of_nonneg_right zero_le_one)
    have ha3le : a3 ≤ log (Q + 1) := by
      rw [ha3]
      exact log_le_log hqR (le_trans hqQ (by rw [hQ]; exact le_add_of_nonneg_right zero_le_one))
    have hεK : (0 : ℝ) < ε * K := mul_pos hε0 hKpos
    have ha1le : a1 ≤ log 4 + lg + |log ε| - lK := by
      rw [ha1, hlg, hlK]
      exact log_quot_le (n := 4) (by norm_num) hgR hε0 hKpos hWpos hWle
    have ha2le : a2 ≤ log 8 + lh + |log ε| - lK := by
      rw [ha2, hlh, hlK]
      exact log_quot_le (n := 8) (by norm_num) hhR hε0 hKpos hzpos hzle
    have hKlog : log E - log 2 ≤ lK := by rw [hlK]; exact log_half_le hE0 hKge
    have hK1 : (1 : ℝ) ≤ K := one_le_of_half hE2 hKge
    have hlK0 : 0 ≤ lK := by rw [hlK]; exact log_nonneg hK1
    have hlg1 : lg + lh ≤ ρ * Y := by
      rw [hlg, hlh]
      exact le_trans (add_le_add hgu hhu) (le_of_eq (by rw [hρ]; ring))
    have hsum : (1 - d) * (lg + lh) ≤ (ρ - R) * Y / 2 :=
      sum_small (sub_nonneg.2 hd1.le) hlg1 hdρ
    have hfinal : (ρ - R) * Y / 2 ≤ CA + CB + log (CE + 1) + log (Q + 1) + 11 + 2 * |log ε| :=
      closing d a1 a2 a3 lg lh lc lK (log E) (log (Q + 1)) (log (CE + 1)) (|log ε|)
        ((ρ - R) * Y / 2) CA CB (log 4) (log 8) (log 2) hd0 hd1 hbase' hlc0 hlcle ha3le ha1le
        ha2le hKlog hlK0 log_four_le log_eight_le log_two_le (abs_nonneg _) hsum
        (le_trans (le_of_eq (by ring)) hlogE)
    exact large_contra (A := |log ε|) (lQ := log (Q + 1)) (lC := log (CE + 1)) (Q := Q)
      (S := 100 / ε ^ 2) (M0 := M0) hfinal hM1 hM0 hCA0 hCB0 (abs_nonneg _) hlogQ hlogCE
      (le_trans zero_le_one hQ1) h100.le

  obtain ⟨t, ht1, htK, m, hm⟩ := hhit
  obtain ⟨β, hβ⟩ : ∃ v : ℚ, v = (((t : ℤ) * c - m * g : ℤ) : ℚ) / (g : ℚ) := ⟨_, rfl⟩
  refine ⟨β, β - (t : ℚ) / ((g : ℚ) * h), ?_⟩
  have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg0.ne'
  have hhq : (h : ℚ) ≠ 0 := by exact_mod_cast hh0.ne'
  have hβR : (β : ℝ) = (t : ℝ) * x - m := by
    rw [hβ, hx]; push_cast; field_simp
  have hnear : |(β : ℝ) - y| < ε / 2 := by rw [hβR]; exact hm
  rw [abs_lt] at hnear
  have htR : (0 : ℝ) < t := by exact_mod_cast ht1
  have hdiff : (β : ℝ) - ((β - (t : ℚ) / ((g : ℚ) * h) : ℚ) : ℝ) = (t : ℝ) / ((g : ℝ) * h) := by
    push_cast; ring
  refine ⟨by rw [hy] at hnear; linarith, by rw [hy] at hnear; linarith, ?_, ?_, ?_, ?_⟩
  · have h1 : (0 : ℝ) < (t : ℝ) / ((g : ℝ) * h) := div_pos htR (mul_pos hgR hhR)
    linarith
  · rw [hdiff, div_le_iff₀ (mul_pos hgR hhR)]
    refine le_trans htK (le_trans hKle (le_of_eq ?_))
    rw [hEd]; ring
  · rw [← hg]
    refine ⟨(t : ℤ) * c - m * g, ?_⟩
    rw [hβ, div_mul_cancel₀ _ hgq]
  · rw [← hh]
    refine ⟨-((t : ℤ) * v0) - m * h, ?_⟩
    have hcvq : (c : ℚ) * h + v0 * g = 1 := by exact_mod_cast hcv
    rw [hβ]
    push_cast
    field_simp
    linear_combination (t : ℚ) * hcvq

/-- A rational with denominator dividing `l ^ n` is `m / l ^ n`. -/
lemma lat_pow {l n g : ℕ} {q : ℚ} (hq : InLat g q) (hg : g ∣ l ^ n) (hl : l ≠ 0) :
    ∃ m : ℤ, (q : ℝ) = (m : ℝ) / (l : ℝ) ^ n := by
  obtain ⟨m, hm⟩ := hq.mono hg
  refine ⟨m, ?_⟩
  have hlR : (l : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hl)
  rw [eq_div_iff hlR]
  have h1 : (q : ℝ) * ((l ^ n : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hm
  rwa [Nat.cast_pow] at h1

/-- **A split into two sets with a common prime.**  Below the ratio `λ(A) + λ(B)` generic numbers have
arbitrarily late empty intervals. -/
theorem residual_of_split (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hE : EvertseCor1 (primes l))
    (A B : Finset (Fin s)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hco : ∀ r : ℕ, r.Prime → ∃ i, ¬ r ∣ l i) (hAB : A ∪ B = univ)
    {rA rB : ℕ} (hrA : rA.Prime) (hdA : ∀ i ∈ A, rA ∣ l i) (hrB : rB.Prime) (hdB : ∀ i ∈ B, rB ∣ l i)
    (R : ℝ) (hR : R < lam l A hA + lam l B hB) :
    {ξ : ℝ | ∀ N : ℝ, ∃ Y : ℝ, N ≤ Y ∧ Empty l ξ Y (R * Y)} ∈ residual ℝ := by
  set ρ : ℝ := lam l A hA + lam l B hB with hρ
  have hρ0 : 0 < ρ := add_pos (lam_pos hl A hA hrA hdA) (lam_pos hl B hB hrB hdB)
  obtain ⟨R', hR'0, hRR', hR'ρ⟩ : ∃ R' : ℝ, 0 < R' ∧ R < R' ∧ R' < ρ := by
    refine ⟨(max R 0 + ρ) / 2, ?_, ?_, ?_⟩
    · have := le_max_right R 0; linarith
    · have h1 := le_max_left R 0
      have h2 : max R 0 < ρ := max_lt hR hρ0
      linarith
    · have h2 : max R 0 < ρ := max_lt hR hρ0
      linarith
  set P : ℝ := ∑ t, (l t : ℝ) with hP
  have hlP : ∀ i, (l i : ℝ) ≤ P := fun i =>
    single_le_sum (f := fun t => (l t : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
  set U : ℕ → Set ℝ := fun N => ⋃ (Y : ℝ) (_ : (N : ℝ) ≤ Y)
    (_ : R * Y ≤ R' * Y - log (2 * P)) (β : ℚ) (γ : ℚ) (_ : (γ : ℝ) < β)
    (_ : (β : ℝ) - γ ≤ exp (-(R' * Y))) (_ : InLat (gcdA l A Y) β) (_ : InLat (gcdA l B Y) γ),
    Set.Ioo (β : ℝ) (β + exp (-(R' * Y))) with hU
  have hopen : ∀ N, IsOpen (U N) := fun N => by
    exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo
  have hdense : ∀ N, Dense (U N) := by
    intro N
    refine dense_of_exists_between fun a b hab => ?_
    set Y0 : ℝ := max N (log (2 * P) / (R' - R)) with hY0
    obtain ⟨Y, hY, β, γ, h1, h2, h3, h4, h5, h6⟩ :=
      dense_points hl hE A B hA hB hco hAB hrA hdA hrB hdB hR'0 hR'ρ a b hab Y0
    have hYN : (N : ℝ) ≤ Y := le_trans (le_max_left _ _) hY
    have hRR : R * Y ≤ R' * Y - log (2 * P) := by
      have h7 : log (2 * P) / (R' - R) ≤ Y := le_trans (le_max_right _ _) hY
      rw [div_le_iff₀ (sub_pos.2 hRR')] at h7
      linarith
    set w : ℝ := min (exp (-(R' * Y))) (b - β) with hw
    have hw0 : 0 < w := lt_min (exp_pos _) (sub_pos.2 h2)
    have hw1 : w ≤ exp (-(R' * Y)) := min_le_left _ _
    have hw2 : w ≤ b - β := min_le_right _ _
    refine ⟨β + w / 2, ?_, by linarith, by linarith⟩
    simp only [hU, Set.mem_iUnion]
    exact ⟨Y, hYN, hRR, β, γ, h3, h4, h5, h6, by linarith, by linarith⟩
  have hres : (⋂ N, U N) ∈ residual ℝ :=
    countable_iInter_mem.2 fun N => residual_of_dense_open (hopen N) (hdense N)
  refine mem_of_superset hres fun ξ hξ N => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (max N 0)
  have h := Set.mem_iInter.1 hξ n
  simp only [hU, Set.mem_iUnion] at h
  obtain ⟨Y, hYn, hRR, β, γ, hγβ, hdist, hβl, hγl, hlo, hhi⟩ := h
  have hYN : N ≤ Y := le_trans (le_max_left _ _) (le_trans hn hYn)
  have hY0 : 0 ≤ Y := le_trans (le_max_right _ _) (le_trans hn hYn)
  refine ⟨Y, hYN, fun i k hk1 hk2 => ?_⟩
  have hl0 : l i ≠ 0 := by have := hl i; omega
  have hlR : (2 : ℝ) ≤ l i := by exact_mod_cast hl i
  have hlog : 0 < log (l i) := log_pos (by linarith)
  set ni : ℕ := ⌊Y / log (l i)⌋₊ with hni
  have hnk : ni < k := by
    have h1 : Y / log (l i) < k := by rwa [div_lt_iff₀ hlog]
    have h2 : (ni : ℝ) ≤ Y / log (l i) := Nat.floor_le (div_nonneg hY0 hlog.le)
    exact_mod_cast lt_of_le_of_lt h2 h1
  -- the approximant of this base
  have happ : ∃ m : ℤ, (m : ℝ) / (l i : ℝ) ^ ni ≤ ξ ∧
      ξ - (m : ℝ) / (l i : ℝ) ^ ni < 2 * exp (-(R' * Y)) := by
    have hiAB : i ∈ A ∪ B := by rw [hAB]; exact mem_univ i
    have hex := exp_pos (-(R' * Y))
    rcases mem_union.1 hiAB with hiA | hiB
    · obtain ⟨m, hm⟩ := lat_pow hβl (gcdA_dvd l A Y hiA) hl0
      refine ⟨m, ?_, ?_⟩
      · rw [← hm]; exact hlo.le
      · rw [← hm]; linarith
    · obtain ⟨m, hm⟩ := lat_pow hγl (gcdA_dvd l B Y hiB) hl0
      refine ⟨m, ?_, ?_⟩
      · rw [← hm]; linarith
      · rw [← hm]; linarith
  obtain ⟨m, hm1, hm2⟩ := happ
  -- the place `k + 1` is still within reach
  have hreach : 2 * exp (-(R' * Y)) * (l i : ℝ) ^ (k + 1) ≤ 1 := by
    have h1 : ((k : ℝ) + 1) * log (l i) ≤ R' * Y - log 2 := by
      have h2 : log (l i) ≤ log P := log_le_log (by linarith) (hlP i)
      have h3 : log (2 * P) = log 2 + log P :=
        log_mul two_ne_zero (by linarith [hlP i] : P ≠ 0)
      linarith
    have h4 : (l i : ℝ) ^ (k + 1) ≤ exp (R' * Y - log 2) := by
      have e : (l i : ℝ) ^ (k + 1) = exp (((k : ℝ) + 1) * log (l i)) := by
        have := exp_log (show (0 : ℝ) < l i by linarith)
        conv_lhs => rw [← this]
        rw [← exp_nat_mul]
        push_cast
        ring_nf
      rw [e]; exact exp_le_exp.2 h1
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_pos two_pos (exp_pos (-(R' * Y)))).le
    refine le_trans h5 (le_of_eq ?_)
    rw [sub_eq_add_neg, exp_add, exp_neg (log 2), exp_log two_pos, exp_neg (R' * Y)]
    field_simp
  have hnear : (ξ - (m : ℝ) / (l i : ℝ) ^ ni) * (l i : ℝ) ^ (k + 1) < 1 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hm2 (pow_pos (by linarith) _)) hreach
  have hz := fun j (hj : ni < j) (hjk : j ≤ k + 1) =>
    digit_zero_of_near (l := l i) (r := l i) (k := ni) (n := k) dvd_rfl hl0 hl0 m hm1 hnear hj hjk
  exact ⟨hz k hnk (by omega), hz (k + 1) (by omega) le_rfl⟩

end TwoPrimesExactRatio
