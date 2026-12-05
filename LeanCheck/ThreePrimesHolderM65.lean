import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import LeanCheck.ThreePrimesParentsM62
import LeanCheck.ThreePrimesSigmaM64

/-!
# ThreePrimesHolderM65: Hölder over groups of levels

For `S = ∑_{m < j ≤ N} p^((j-1)^2) V_j`, `V_j` uniform on the digits of level `j`, the sum
`∑_{h mod q} |E e(h S / q)|^2` is bounded by Hölder's inequality applied to `P` disjoint groups of
consecutive levels, each with `p^(b^2 - a^2) ≥ q`.  Inside one group the digits of `h` in the mixed
radices `p^(2j-1)` are different for different `h`, so the sum over `h` of the `P`-th powers is at
most a product over the levels.

* `holder_prod`: Hölder's inequality for `P` factors.
* `digit_inj`: the digits determine `h`.
* `holder_bound`: `∑_h ... ≤ (1 + 10 ρ^(2P-2) / r^2)^(n/P)`.
* `holder_E`: hence `E ≤ sqrt((1 + 10 ρ^(2P-2)/r^2)^(n/P) - 1) + β` for the ball.
* `holder_count`: the same with greedily chosen groups, for `q ≤ p^L` and `m^2 + P (L + 2N) ≤ N^2`.
* `power_decay`: `log_p q ≤ C N^(2 - δ)` gives `E ≤ C' exp(-c' N^δ)`.
* `log_limit`: `log_p q ≤ c N^2 / log N` with `c < 2 log(1/ρ)` gives `E → 0` uniformly in `q`.
* `power_decay_zero`, `log_limit_sigma`: targets `0`, with `σ(r)` of `ThreePrimesSigmaM64`.
No `sorry`, no new axiom.
-/

namespace ThreePrimesHolderM65

open Finset Real Filter Topology ThreePrimesAllBlocksM54 ThreePrimesAllModuliM55 ThreePrimesSegmentsM56
  ThreePrimesParentsM62 ThreePrimesSigmaM64
open scoped Classical

/-! ### Hölder for several factors -/

lemma holder_prod {ι κ : Type*} (H : Finset ι) (T : Finset κ) (hT : T.Nonempty) (f : κ → ι → ℝ)
    (hf : ∀ t ∈ T, ∀ h ∈ H, 0 ≤ f t h) :
    ∑ h ∈ H, ∏ t ∈ T, f t h
      ≤ ∏ t ∈ T, (∑ h ∈ H, f t h ^ T.card) ^ ((T.card : ℝ)⁻¹) := by
  set P := T.card with hP
  have hP0 : P ≠ 0 := hT.card_pos.ne'
  have hPr : (0 : ℝ) < P := by exact_mod_cast hT.card_pos
  set F : κ → ℝ := fun t => (∑ h ∈ H, f t h ^ P) ^ ((P : ℝ)⁻¹) with hF
  have hsum0 : ∀ t ∈ T, 0 ≤ ∑ h ∈ H, f t h ^ P := fun t ht =>
    sum_nonneg (fun h hh => pow_nonneg (hf t ht h hh) _)
  have hF0 : ∀ t ∈ T, 0 ≤ F t := fun t ht => rpow_nonneg (hsum0 t ht) _
  by_cases hz : ∃ t ∈ T, ∑ h ∈ H, f t h ^ P = 0
  · obtain ⟨t, ht, h0⟩ := hz
    have hall : ∀ h ∈ H, f t h = 0 := by
      intro h hh
      have h1 := (sum_eq_zero_iff_of_nonneg (fun x hx => pow_nonneg (hf t ht x hx) P)).mp h0 h hh
      exact pow_eq_zero_iff hP0 |>.mp h1
    have hl : ∑ h ∈ H, ∏ t ∈ T, f t h = 0 :=
      sum_eq_zero (fun h hh => prod_eq_zero ht (hall h hh))
    rw [hl]
    exact prod_nonneg (fun t ht => hF0 t ht)
  push Not at hz
  have hSpos : ∀ t ∈ T, 0 < ∑ h ∈ H, f t h ^ P := fun t ht =>
    lt_of_le_of_ne (hsum0 t ht) (Ne.symm (hz t ht))
  have hFpos : ∀ t ∈ T, 0 < F t := fun t ht => rpow_pos_of_pos (hSpos t ht) _
  have hFpow : ∀ t ∈ T, F t ^ P = ∑ h ∈ H, f t h ^ P := fun t ht =>
    rpow_inv_natCast_pow (hsum0 t ht) hP0
  have key : ∀ h ∈ H, ∏ t ∈ T, f t h
      ≤ (∏ t ∈ T, F t) * ∑ t ∈ T, (P : ℝ)⁻¹ * (f t h / F t) ^ P := by
    intro h hh
    have hg : ∀ t ∈ T, 0 ≤ f t h / F t := fun t ht => div_nonneg (hf t ht h hh) (hFpos t ht).le
    have h1 := geom_mean_le_arith_mean_weighted T (fun _ => (P : ℝ)⁻¹)
      (fun t => (f t h / F t) ^ P) (fun _ _ => (inv_pos.mpr hPr).le)
      (by
        rw [sum_const, nsmul_eq_mul, ← hP]
        field_simp)
      (fun t ht => pow_nonneg (hg t ht) _)
    have h2 : ∏ t ∈ T, ((f t h / F t) ^ P) ^ ((P : ℝ)⁻¹) = ∏ t ∈ T, f t h / F t :=
      prod_congr rfl (fun t ht => pow_rpow_inv_natCast (hg t ht) hP0)
    rw [h2, prod_div_distrib, div_le_iff₀ (prod_pos hFpos)] at h1
    rwa [mul_comm]
  refine le_trans (sum_le_sum key) (le_of_eq ?_)
  rw [← mul_sum, sum_comm]
  have h3 : ∀ t ∈ T, ∑ h ∈ H, (P : ℝ)⁻¹ * (f t h / F t) ^ P = (P : ℝ)⁻¹ := by
    intro t ht
    have h4 : ∀ h ∈ H, (P : ℝ)⁻¹ * (f t h / F t) ^ P
        = (P : ℝ)⁻¹ * (F t ^ P)⁻¹ * f t h ^ P := by
      intro h _
      rw [div_pow]
      ring
    rw [sum_congr rfl h4, ← mul_sum, ← hFpow t ht]
    have : F t ^ P ≠ 0 := pow_ne_zero _ (hFpos t ht).ne'
    field_simp
  rw [sum_congr rfl h3, sum_const, nsmul_eq_mul, ← hP]
  have : (P : ℝ) * (P : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hPr.ne'
  rw [this, mul_one]

/-! ### Digits -/

/-- the radix product `∏_{a < i < j} T i` -/
def W (p a j : ℕ) : ℕ := ∏ i ∈ Ico (a + 1) j, T p i

/-- the centred fractional part of `h W_j / q` -/
noncomputable def zz (p q a j h : ℕ) : ℝ :=
  ((h * W p a j : ℕ) : ℝ) / q - round (((h * W p a j : ℕ) : ℝ) / q)

noncomputable def dig (p q a j h : ℕ) : ℤ := round ((T p j : ℝ) * zz p q a j h)

lemma W_succ (p a j : ℕ) (h : a + 1 ≤ j) : W p a (j + 1) = W p a j * T p j := by
  unfold W
  rw [prod_Ico_succ_top h]

lemma zz_succ (p q a j h : ℕ) (hj : a + 1 ≤ j) :
    zz p q a (j + 1) h = (T p j : ℝ) * zz p q a j h - dig p q a j h := by
  set x : ℝ := ((h * W p a j : ℕ) : ℝ) / q with hx
  have h1 : ((h * W p a (j + 1) : ℕ) : ℝ) / q
      = (T p j : ℝ) * (x - round x) + (((T p j : ℤ) * round x : ℤ) : ℝ) := by
    rw [W_succ p a j hj, hx]
    push_cast
    ring
  unfold zz dig zz
  rw [← hx, h1, round_add_intCast]
  push_cast
  ring

lemma zz_bounds (p q a j h : ℕ) : -(1 / 2) ≤ zz p q a j h ∧ zz p q a j h < 1 / 2 := by
  unfold zz
  set x : ℝ := ((h * W p a j : ℕ) : ℝ) / q
  have h1 := round_le_add_half x
  have h2 := sub_half_lt_round x
  constructor <;> linarith

/-- if `p^(b^2 - a^2) ≥ q` the digits of the levels `(a, b]` determine `h` modulo `q` -/
lemma digit_inj (p q a b h1 h2 : ℕ) (hq : 0 < q) (hab : a < b)
    (hbig : q ≤ W p a (b + 1)) (hh1 : h1 < q) (hh2 : h2 < q)
    (hd : ∀ j ∈ Ioc a b, dig p q a j h1 = dig p q a j h2) : h1 = h2 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hstep : ∀ j, a + 1 ≤ j → j ≤ b + 1 →
      zz p q a j h1 - zz p q a j h2
        = (∏ i ∈ Ico (a + 1) j, (T p i : ℝ)) * (zz p q a (a + 1) h1 - zz p q a (a + 1) h2) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; simp
    | succ j hj ih =>
      intro hjb
      have h3 := ih (by omega)
      rw [zz_succ p q a j h1 hj, zz_succ p q a j h2 hj,
        hd j (mem_Ioc.mpr ⟨by omega, by omega⟩), prod_Ico_succ_top hj]
      have e : (T p j : ℝ) * zz p q a j h1 - (dig p q a j h2 : ℝ)
          - ((T p j : ℝ) * zz p q a j h2 - (dig p q a j h2 : ℝ))
          = (T p j : ℝ) * (zz p q a j h1 - zz p q a j h2) := by ring
      rw [e, h3]
      ring
  set u := zz p q a (a + 1) h1 - zz p q a (a + 1) h2 with hu
  have hlast := hstep (b + 1) (by omega) le_rfl
  have hWr : (∏ i ∈ Ico (a + 1) (b + 1), (T p i : ℝ)) = (W p a (b + 1) : ℝ) := by
    unfold W
    push_cast
    rfl
  rw [hWr] at hlast
  have hub : |(W p a (b + 1) : ℝ) * u| < 1 := by
    rw [← hlast, abs_lt]
    have z1 := zz_bounds p q a (b + 1) h1
    have z2 := zz_bounds p q a (b + 1) h2
    constructor <;> linarith [z1.1, z1.2, z2.1, z2.2]
  have huq : |(q : ℝ) * u| < 1 := by
    refine lt_of_le_of_lt ?_ hub
    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbig) (abs_nonneg _)
  have hW1 : W p a (a + 1) = 1 := by simp [W]
  have hqu : ∃ k : ℤ, (q : ℝ) * u = (((h1 : ℤ) - h2 - k * q : ℤ) : ℝ) := by
    refine ⟨round ((h1 : ℝ) / q) - round ((h2 : ℝ) / q), ?_⟩
    rw [hu]
    unfold zz
    rw [hW1, mul_one, mul_one]
    push_cast
    field_simp
    ring
  obtain ⟨k, hk⟩ := hqu
  rw [hk] at huq
  have h4 : |(h1 : ℤ) - h2 - k * q| < 1 := by exact_mod_cast huq
  have h5 : (h1 : ℤ) - h2 - k * q = 0 := Int.abs_lt_one_iff.mp h4
  have h6 : (q : ℤ) ∣ (h1 : ℤ) - h2 := ⟨k, by rw [mul_comm]; omega⟩
  have h7 : |(h1 : ℤ) - h2| < q := by
    rw [abs_lt]
    constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd h6 h7
  omega

/-! ### One level -/

lemma interval_geom (u w : ℕ) (x : ℝ) (hx : 0 < nd x) :
    ‖∑ t ∈ Ico u w, e (t * x)‖ ≤ 1 / (2 * nd x) := by
  rcases le_or_gt w u with h | h
  · rw [Ico_eq_empty_of_le h, sum_empty, norm_zero]
    positivity
  have hnd : nd x ≤ 1 / 2 := nd_le_half x
  have hsin : 2 * nd x ≤ |sin (π * x)| := by
    have h1 : |sin (π * x)| = |sin (π * nd x)| := by
      have h2 : π * x = π * (x - round x) + (round x : ℤ) * π := by
        ring
      rw [h2, sin_add_int_mul_pi, abs_mul]
      have h3 : |((-1 : ℝ)) ^ (round x)| = 1 := by
        rw [abs_zpow, abs_neg, abs_one, one_zpow]
      rw [h3, one_mul]
      unfold nd
      rcases abs_cases (x - round x) with ⟨h4, _⟩ | ⟨h4, _⟩
      · rw [h4]
      · rw [h4, mul_neg, sin_neg, abs_neg]
    rw [h1]
    refine le_trans ?_ (le_abs_self _)
    have h5 := mul_le_sin (x := π * nd x) (mul_nonneg pi_pos.le (nd_nonneg x))
      (by nlinarith [pi_pos])
    have e : 2 / π * (π * nd x) = 2 * nd x := by field_simp
    linarith
  have h1 : ‖e x - 1‖ = 2 * |sin (π * x)| := norm_e_sub_one x
  have hne : e x ≠ 1 := by
    intro hc
    rw [hc, sub_self, norm_zero] at h1
    linarith
  have hsum : ∑ t ∈ Ico u w, e (t * x) = e (u * x) * ∑ s ∈ range (w - u), e x ^ s := by
    rw [sum_Ico_eq_sum_range, mul_sum]
    refine sum_congr rfl (fun s _ => ?_)
    rw [← e_nat_mul, ← e_add]
    congr 1
    push_cast
    ring
  rw [hsum, norm_mul, norm_e, one_mul, geom_sum_eq hne, norm_div, h1]
  have h2 : ‖e x ^ (w - u) - 1‖ ≤ 2 := by
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_pow, norm_e, one_pow, norm_one]
    norm_num
  have h3 : 4 * nd x ≤ 2 * |sin (π * x)| := by linarith
  have h4 := div_le_div₀ zero_le_two h2 (mul_pos (by norm_num : (0 : ℝ) < 4) hx) h3
  refine le_trans h4 (le_of_eq ?_)
  field_simp
  ring

/-- a window of residues: the mean is at most `1 / (card * ‖x‖)` -/
lemma window_mean (θ : ℕ → ℝ) (r : ℝ) (p j : ℕ) (hp : 0 < p) (hr0 : 0 < r) (hr : r < 1 / 2)
    (hT : 1 ≤ r * (T p j : ℝ)) (x : ℝ) (hx : 0 < nd x) :
    ‖mean (J θ r p j) x‖ ≤ 1 / (r * (T p j : ℝ) * nd x) := by
  have hTn : 0 < T p j := T_pos hp
  have hcard : r * (T p j : ℝ) ≤ ((J θ r p j).card : ℝ) := by
    rcases eq_or_lt_of_le hT with h | h
    · rw [← h]
      have h1 : (J θ r p j).Nonempty := by
        have h2 : (Ints (T p j) r (θ j) 0).Nonempty := by
          refine ⟨⌊(T p j : ℝ) * (θ j - r) - 0⌋ + 1, mem_Ints.mpr ⟨?_, ?_⟩⟩
          · push_cast
            exact Int.lt_floor_add_one _
          · push_cast
            have := Int.floor_le ((T p j : ℝ) * (θ j - r) - 0)
            nlinarith
        rw [J, ← card_pos, card_Win hTn hr, card_pos]
        exact h2
      exact_mod_cast h1.card_pos
    · have h1 := (card_Win_bounds (θ := θ j) (s := 0) hTn hr h).1
      rw [J]
      linarith
  have hcpos : (0 : ℝ) < ((J θ r p j).card : ℝ) :=
    lt_of_lt_of_le (lt_of_lt_of_le one_pos hT) hcard
  obtain ⟨a0, len, ha0, hlen, _, hmem⟩ := Win_intervals (T p j) hTn r (θ j) hr0 hr
  set w1 := min (a0 + len) (T p j) with hw1
  set w2 := a0 + len - T p j with hw2
  have hsplit : J θ r p j = Ico a0 w1 ∪ Ico 0 w2 := by
    ext t
    rw [J, hmem t, mem_union, mem_Ico, mem_Ico]
    omega
  have hdisj : Disjoint (Ico a0 w1) (Ico 0 w2) := by
    rw [disjoint_left]
    intro t h1 h2
    rw [mem_Ico] at h1 h2
    omega
  have hsum : ‖∑ t ∈ J θ r p j, e (t * x)‖ ≤ 1 / nd x := by
    rw [hsplit, sum_union hdisj]
    refine le_trans (norm_add_le _ _) ?_
    refine le_trans (add_le_add (interval_geom a0 w1 x hx) (interval_geom 0 w2 x hx))
      (le_of_eq ?_)
    field_simp
    ring
  unfold mean
  rw [norm_div, Complex.norm_natCast]
  refine le_trans (div_le_div₀ (by positivity) hsum (lt_of_lt_of_le one_pos hT) hcard)
    (le_of_eq ?_)
  field_simp

/-- the majorant of one level as a function of the digit -/
noncomputable def gg (ρ r : ℝ) (d : ℤ) : ℝ :=
  if d = 0 then 1 else min ρ (1 / (r * (|(d : ℝ)| - 1 / 2)))

lemma gg_nonneg (ρ r : ℝ) (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (d : ℤ) : 0 ≤ gg ρ r d := by
  unfold gg
  split_ifs with h
  · exact zero_le_one
  · refine le_min hρ (div_nonneg zero_le_one (mul_nonneg hr ?_))
    have h1 : (1 : ℤ) ≤ |d| := Int.one_le_abs h
    have h2 : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast h1
    linarith

lemma level_bound (θ : ℕ → ℝ) (r ρ : ℝ) (p q a j h : ℕ) (hp : 0 < p) (hr0 : 0 < r) (hr : r < 1 / 2)
    (hj : a + 1 ≤ j) (hT : 1 ≤ r * (T p j : ℝ))
    (hfac : ∀ x : ℝ, 1 / (2 * (T p j : ℝ)) ≤ nd x → ‖mean (J θ r p j) x‖ ≤ ρ) :
    ‖mean (J θ r p j) (((h * W p a j : ℕ) : ℝ) / q)‖ ≤ gg ρ r (dig p q a j h) := by
  set x : ℝ := ((h * W p a j : ℕ) : ℝ) / q with hx
  set z := zz p q a j h with hz
  set d := dig p q a j h with hd
  have hTr : (0 : ℝ) < T p j := by exact_mod_cast T_pos hp
  have hnd : nd x = |z| := by
    rw [hz]
    rfl
  unfold gg
  split_ifs with h0
  · exact norm_mean_le_one _ _
  have h1 : (1 : ℤ) ≤ |d| := Int.one_le_abs h0
  have h2 : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast h1
  have hnext : zz p q a (j + 1) h = (T p j : ℝ) * z - d := zz_succ p q a j h hj
  have hbig : |(d : ℝ)| - 1 / 2 ≤ (T p j : ℝ) * |z| := by
    have h3 := zz_bounds p q a (j + 1) h
    have h4 : |zz p q a (j + 1) h| ≤ 1 / 2 := abs_le.mpr ⟨h3.1, h3.2.le⟩
    have h5 : (d : ℝ) = (T p j : ℝ) * z - zz p q a (j + 1) h := by
      rw [hnext]
      ring
    have h6 := abs_sub ((T p j : ℝ) * z) (zz p q a (j + 1) h)
    rw [← h5, abs_mul, abs_of_pos hTr] at h6
    linarith
  have hhalf : 0 < |(d : ℝ)| - 1 / 2 := by linarith
  have hzpos : 0 < |z| := by
    rcases (abs_nonneg z).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hbig
      linarith
  refine le_min (hfac x ?_) ?_
  · rw [hnd, div_le_iff₀ (mul_pos two_pos hTr)]
    have e : |z| * (2 * (T p j : ℝ)) = 2 * ((T p j : ℝ) * |z|) := by ring
    linarith
  · have h3 := window_mean θ r p j hp hr0 hr hT x (hnd ▸ hzpos)
    refine le_trans h3 ?_
    rw [hnd, mul_assoc]
    exact one_div_le_one_div_of_le (mul_pos hr0 hhalf) (mul_le_mul_of_nonneg_left hbig hr0.le)

lemma sum_inv_sq (D : ℕ) : ∑ k ∈ range D, 1 / ((k : ℝ) + 1 / 2) ^ 2 ≤ 5 := by
  have key : ∀ n, ∑ k ∈ range (n + 1), 1 / ((k : ℝ) + 1 / 2) ^ 2 ≤ 5 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => norm_num [sum_range_one]
    | succ n ih =>
      rw [sum_range_succ]
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : 1 / (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ 2
          ≤ 1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
        have e : 1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1)
            = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
          push_cast
          field_simp
          ring
        rw [e]
        refine one_div_le_one_div_of_le (by positivity) ?_
        push_cast
        nlinarith
      linarith
  rcases D with _ | n
  · simp
  · refine le_trans (key n) ?_
    have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith

lemma sum_gg (ρ r : ℝ) (hρ : 0 ≤ ρ) (hr : 0 < r) (P D : ℕ) (hP : 1 ≤ P) :
    ∑ d ∈ Icc (-(D : ℤ)) D, gg ρ r d ^ (2 * P) ≤ 1 + 10 * ρ ^ (2 * P - 2) / r ^ 2 := by
  have hterm : ∀ d : ℤ, d ≠ 0 → gg ρ r d ^ (2 * P)
      ≤ ρ ^ (2 * P - 2) / r ^ 2 * (1 / (|(d : ℝ)| - 1 / 2) ^ 2) := by
    intro d hd
    have h1 : (1 : ℤ) ≤ |d| := Int.one_le_abs hd
    have h2 : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast h1
    have h3 : 0 < |(d : ℝ)| - 1 / 2 := by linarith
    have h0 := gg_nonneg ρ r hρ hr.le d
    have hg : gg ρ r d = min ρ (1 / (r * (|(d : ℝ)| - 1 / 2))) := by
      unfold gg
      rw [ite_eq_right hd]
    have e : 2 * P = (2 * P - 2) + 2 := by omega
    conv_lhs => rw [e, pow_add]
    have h4 : gg ρ r d ^ (2 * P - 2) ≤ ρ ^ (2 * P - 2) :=
      pow_le_pow_left₀ h0 (hg ▸ min_le_left _ _) _
    have h5 : gg ρ r d ^ 2 ≤ (1 / (r * (|(d : ℝ)| - 1 / 2))) ^ 2 :=
      pow_le_pow_left₀ h0 (hg ▸ min_le_right _ _) _
    refine le_trans (mul_le_mul h4 h5 (sq_nonneg _) (pow_nonneg hρ _)) (le_of_eq ?_)
    have a1 : r ≠ 0 := hr.ne'
    have a2 : |(d : ℝ)| - 1 / 2 ≠ 0 := h3.ne'
    field_simp
  have hsplit : Icc (-(D : ℤ)) D
      = insert 0 ((range D).image (fun k : ℕ => (k : ℤ) + 1)
          ∪ (range D).image (fun k : ℕ => -((k : ℤ) + 1))) := by
    ext d
    simp only [mem_Icc, mem_insert, mem_union, mem_image, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy d 0 with h | h | h
      · exact Or.inr (Or.inr ⟨(-d - 1).toNat, by omega, by omega⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨(d - 1).toNat, by omega, by omega⟩)
    · rintro (h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩) <;> omega
  have h0n : (0 : ℤ) ∉ (range D).image (fun k : ℕ => (k : ℤ) + 1)
      ∪ (range D).image (fun k : ℕ => -((k : ℤ) + 1)) := by
    simp only [mem_union, mem_image, mem_range, not_or, not_exists, not_and]
    constructor <;> intro k _ <;> omega
  have hdisj : Disjoint ((range D).image (fun k : ℕ => (k : ℤ) + 1))
      ((range D).image (fun k : ℕ => -((k : ℤ) + 1))) := by
    rw [disjoint_left]
    intro d h1 h2
    rw [mem_image] at h1 h2
    obtain ⟨k, _, rfl⟩ := h1
    obtain ⟨l, _, h⟩ := h2
    omega
  rw [hsplit, sum_insert h0n, sum_union hdisj,
    sum_image (fun a _ b _ h => by omega), sum_image (fun a _ b _ h => by omega)]
  have hg0 : gg ρ r 0 = 1 := by simp [gg]
  rw [hg0, one_pow]
  have hside : ∀ s : ℤ, |(s : ℝ)| = 1 → ∑ k ∈ range D, gg ρ r (s * ((k : ℤ) + 1)) ^ (2 * P)
      ≤ ρ ^ (2 * P - 2) / r ^ 2 * 5 := by
    intro s hs
    have h1 : ∀ k ∈ range D, gg ρ r (s * ((k : ℤ) + 1)) ^ (2 * P)
        ≤ ρ ^ (2 * P - 2) / r ^ 2 * (1 / ((k : ℝ) + 1 / 2) ^ 2) := by
      intro k _
      have hs0 : s ≠ 0 := by
        intro h
        rw [h] at hs
        simp at hs
      have h2 := hterm (s * ((k : ℤ) + 1)) (mul_ne_zero hs0 (by omega))
      have e : |((s * ((k : ℤ) + 1) : ℤ) : ℝ)| - 1 / 2 = (k : ℝ) + 1 / 2 := by
        have e2 : ((s * ((k : ℤ) + 1) : ℤ) : ℝ) = (s : ℝ) * ((k : ℝ) + 1) := by
          push_cast
          ring
        rw [e2, abs_mul, hs, one_mul, abs_of_nonneg (by positivity)]
        ring
      rwa [e] at h2
    refine le_trans (sum_le_sum h1) ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_inv_sq D)
      (div_nonneg (pow_nonneg hρ _) (sq_nonneg _))
  have h1 := hside 1 (by norm_num)
  have h2 := hside (-1) (by norm_num)
  simp only [one_mul] at h1
  simp only [neg_one_mul] at h2
  have e : 10 * ρ ^ (2 * P - 2) / r ^ 2
      = ρ ^ (2 * P - 2) / r ^ 2 * 5 + ρ ^ (2 * P - 2) / r ^ 2 * 5 := by ring
  linarith

/-! ### One group, then all groups -/

lemma Q_mul_W (p a j : ℕ) (hj : a + 1 ≤ j) : Q p j = Q p (a + 1) * W p a j := by
  induction j, hj using Nat.le_induction with
  | base => simp [W]
  | succ j hj ih =>
    obtain ⟨n, hn⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    rw [W_succ p a j hj, ← mul_assoc, ← ih, hn, show n + 1 + 1 = n + 2 from rfl, Q_step]

lemma mean_add_int (F : Finset ℕ) (x : ℝ) (n : ℤ) : mean F (x + n) = mean F x := by
  unfold mean
  congr 1
  refine sum_congr rfl (fun t _ => ?_)
  have : (t : ℝ) * (x + n) = t * x + (((t : ℤ) * n : ℤ) : ℝ) := by
    push_cast
    ring
  rw [this, e_add, e_int, mul_one]

/-- the factor of level `j` at the frequency `h` through the frequency `h' = h Q_{a+1} mod q` -/
lemma fac_eq (θ : ℕ → ℝ) (r : ℝ) (p q a j h : ℕ) (hq : 0 < q) (hj : a + 1 ≤ j) :
    fac θ r p q h j
      = mean (J θ r p j) ((((h * Q p (a + 1) % q) * W p a j : ℕ) : ℝ) / q) := by
  set h' := h * Q p (a + 1) % q with hh'
  have hqr : (q : ℝ) ≠ 0 := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    exact this.ne'
  have h1 : h * Q p j = h' * W p a j + q * ((h * Q p (a + 1) / q) * W p a j) := by
    have h2 := Nat.mod_add_div (h * Q p (a + 1)) q
    rw [Q_mul_W p a j hj, ← mul_assoc]
    conv_lhs => rw [← h2]
    rw [← hh']
    ring
  unfold fac
  have h3 : ((h * Q p j : ℕ) : ℝ) / q
      = ((h' * W p a j : ℕ) : ℝ) / q
        + (((h * Q p (a + 1) / q) * W p a j : ℕ) : ℤ) := by
    rw [h1, Int.cast_natCast]
    generalize h * Q p (a + 1) / q = k
    push_cast
    field_simp
  rw [h3, mean_add_int]

/-- the sum over all frequencies of the `P`-th powers for one group of levels -/
lemma group_sum (θ : ℕ → ℝ) (r ρ : ℝ) (p q a b P : ℕ) [NeZero q] (hp : 0 < p) (hr0 : 0 < r)
    (hr : r < 1 / 2) (hρ : 0 ≤ ρ) (hP : 1 ≤ P) (hcop : Nat.Coprime p q) (hab : a < b)
    (hbig : q ≤ W p a (b + 1)) (hT : ∀ j ∈ Ioc a b, 1 ≤ r * (T p j : ℝ))
    (hfac : ∀ j ∈ Ioc a b, ∀ x : ℝ, 1 / (2 * (T p j : ℝ)) ≤ nd x → ‖mean (J θ r p j) x‖ ≤ ρ) :
    ∑ h ∈ range q, (∏ j ∈ Ioc a b, ‖fac θ r p q h j‖ ^ 2) ^ P
      ≤ (1 + 10 * ρ ^ (2 * P - 2) / r ^ 2) ^ (b - a) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  set K : ℝ := 1 + 10 * ρ ^ (2 * P - 2) / r ^ 2 with hK
  set G := Ioc a b with hG
  -- reindex the frequencies
  set σ : ℕ → ℕ := fun h => h * Q p (a + 1) % q with hσ
  have hmaps : ∀ h ∈ range q, σ h ∈ range q := fun h _ => mem_range.mpr (Nat.mod_lt _ hq)
  have hcoQ : Nat.Coprime q (Q p (a + 1)) := Nat.Coprime.pow_right _ hcop.symm
  have hinjσ : Set.InjOn σ (range q : Set ℕ) := by
    intro h1 hh1 h2 hh2 heq
    rw [coe_range, Set.mem_Iio] at hh1 hh2
    have h3 : h1 * Q p (a + 1) ≡ h2 * Q p (a + 1) [MOD q] := heq
    have h4 := Nat.ModEq.cancel_right_of_coprime hcoQ h3
    exact Nat.ModEq.eq_of_lt_of_lt h4 hh1 hh2
  have himg : (range q).image σ = range q := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_image_of_injOn hinjσ])
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hx
    exact hmaps h hh
  set F : ℕ → ℝ := fun h' => ∏ j ∈ G, gg ρ r (dig p q a j h') ^ (2 * P) with hF
  have h1 : ∑ h ∈ range q, (∏ j ∈ G, ‖fac θ r p q h j‖ ^ 2) ^ P ≤ ∑ h ∈ range q, F (σ h) := by
    refine sum_le_sum (fun h _ => ?_)
    rw [← prod_pow]
    refine prod_le_prod₀ (fun j _ => by positivity) (fun j hj => ?_)
    have hj' : a + 1 ≤ j := by
      rw [hG, mem_Ioc] at hj
      omega
    rw [← pow_mul, fac_eq θ r p q a j h hq hj']
    exact pow_le_pow_left₀ (norm_nonneg _)
      (level_bound θ r ρ p q a j _ hp hr0 hr hj' (hT j hj) (hfac j hj)) _
  have h2 : ∑ h ∈ range q, F (σ h) = ∑ h' ∈ range q, F h' := by
    rw [← sum_image (f := F) hinjσ, himg]
  -- the digits are different for different frequencies
  set D := q * ∏ j ∈ G, T p j with hD
  set Δ : ℕ → ((j : ℕ) → j ∈ G → ℤ) := fun h' j _ => dig p q a j h' with hΔ
  have hDle : ∀ h' j, j ∈ G → dig p q a j h' ∈ Icc (-(D : ℤ)) D := by
    intro h' j hj
    have hTj : T p j ≤ D := by
      rw [hD]
      refine le_trans ?_ (Nat.le_mul_of_pos_left _ hq)
      exact Nat.le_of_dvd (prod_pos (fun _ _ => T_pos hp)) (dvd_prod_of_mem _ hj)
    have h3 := zz_bounds p q a j h'
    have hTr : (0 : ℝ) ≤ T p j := Nat.cast_nonneg _
    have h4 : |(T p j : ℝ) * zz p q a j h'| ≤ (T p j : ℝ) / 2 := by
      rw [abs_mul, abs_of_nonneg hTr]
      have : |zz p q a j h'| ≤ 1 / 2 := abs_le.mpr ⟨h3.1, h3.2.le⟩
      have := mul_le_mul_of_nonneg_left this hTr
      linarith
    have h5 := abs_sub_round ((T p j : ℝ) * zz p q a j h')
    have h6 : |(dig p q a j h' : ℝ)| ≤ (T p j : ℝ) / 2 + 1 / 2 := by
      unfold dig
      set y := (T p j : ℝ) * zz p q a j h'
      have := abs_sub_abs_le_abs_sub (round y : ℝ) y
      rw [abs_sub_comm] at this
      linarith
    have hT1 : 1 ≤ T p j := T_pos hp
    have h7 : |(dig p q a j h' : ℝ)| ≤ (T p j : ℝ) := by
      have : (1 : ℝ) ≤ T p j := by exact_mod_cast hT1
      linarith
    have h8 : |dig p q a j h'| ≤ (T p j : ℤ) := by exact_mod_cast h7
    rw [mem_Icc]
    have h9 : (T p j : ℤ) ≤ D := by exact_mod_cast hTj
    exact abs_le.mp (le_trans h8 h9)
  have hΔinj : Set.InjOn Δ (range q : Set ℕ) := by
    intro x hx y hy hxy
    rw [coe_range, Set.mem_Iio] at hx hy
    refine digit_inj p q a b x y hq hab hbig hx hy (fun j hj => ?_)
    have := congrFun (congrFun hxy j) (by rw [hG]; exact hj)
    exact this
  have h3 : ∑ h' ∈ range q, F h'
      ≤ ∑ v ∈ G.pi (fun _ => Icc (-(D : ℤ)) D), ∏ j ∈ G.attach, gg ρ r (v j.1 j.2) ^ (2 * P) := by
    have h4 : ∀ h' ∈ range q, F h' = ∏ j ∈ G.attach, gg ρ r (Δ h' j.1 j.2) ^ (2 * P) := by
      intro h' _
      rw [hF]
      exact (prod_attach G (fun j => gg ρ r (dig p q a j h') ^ (2 * P))).symm
    rw [sum_congr rfl h4, ← sum_image (f := fun v => ∏ j ∈ G.attach, gg ρ r (v j.1 j.2) ^ (2 * P))
      hΔinj]
    refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) (fun v _ _ => ?_)
    · obtain ⟨h', _, rfl⟩ := mem_image.mp hv
      exact mem_pi.mpr (fun j hj => hDle h' j hj)
    · exact prod_nonneg (fun j _ => pow_nonneg (gg_nonneg ρ r hρ hr0.le _) _)
  have h5 : ∑ v ∈ G.pi (fun _ => Icc (-(D : ℤ)) D), ∏ j ∈ G.attach, gg ρ r (v j.1 j.2) ^ (2 * P)
      = ∏ _j ∈ G, ∑ d ∈ Icc (-(D : ℤ)) D, gg ρ r d ^ (2 * P) :=
    (prod_sum G (fun _ => Icc (-(D : ℤ)) D) (fun _ d => gg ρ r d ^ (2 * P))).symm
  have h6 : ∏ _j ∈ G, ∑ d ∈ Icc (-(D : ℤ)) D, gg ρ r d ^ (2 * P) ≤ K ^ (b - a) := by
    have h7 : (b - a) = G.card := by rw [hG, Nat.card_Ioc]
    rw [h7, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => sum_nonneg (fun d _ =>
      pow_nonneg (gg_nonneg ρ r hρ hr0.le d) _)) (fun _ _ => sum_gg ρ r hρ hr0 P D hP)
  linarith

/-- **Hölder over groups of levels.** -/
theorem holder_bound (θ : ℕ → ℝ) (r ρ : ℝ) (p q m N : ℕ) [NeZero q] (hp : 0 < p) (hr0 : 0 < r)
    (hr : r < 1 / 2) (hρ : 0 ≤ ρ) (hcop : Nat.Coprime p q) (P : ℕ) (hP : 1 ≤ P) (a b : ℕ → ℕ)
    (hab : ∀ t < P, a t < b t) (hin : ∀ t < P, m ≤ a t ∧ b t ≤ N)
    (hdisj : ∀ s < P, ∀ t < P, s < t → b s ≤ a t)
    (hbig : ∀ t < P, q ≤ W p (a t) (b t + 1))
    (hT : ∀ j ∈ Ioc m N, 1 ≤ r * (T p j : ℝ))
    (hfac : ∀ j ∈ Ioc m N, ∀ x : ℝ, 1 / (2 * (T p j : ℝ)) ≤ nd x → ‖mean (J θ r p j) x‖ ≤ ρ) :
    ∑ h ∈ range q, ∏ j ∈ Ioc m N, ‖fac θ r p q h j‖ ^ 2
      ≤ (1 + 10 * ρ ^ (2 * P - 2) / r ^ 2)
          ^ (((∑ t ∈ range P, (b t - a t) : ℕ) : ℝ) / P) := by
  set K : ℝ := 1 + 10 * ρ ^ (2 * P - 2) / r ^ 2 with hK
  have hK0 : 0 < K := by
    have : 0 ≤ 10 * ρ ^ (2 * P - 2) / r ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hρ _)) (sq_nonneg _)
    linarith
  have hsub : ∀ t < P, Ioc (a t) (b t) ⊆ Ioc m N := by
    intro t ht j hj
    have h1 := hin t ht
    rw [mem_Ioc] at hj ⊢
    omega
  set U := (range P).biUnion (fun t => Ioc (a t) (b t)) with hU
  have hUsub : U ⊆ Ioc m N := by
    intro j hj
    obtain ⟨t, ht, hj'⟩ := mem_biUnion.mp hj
    exact hsub t (mem_range.mp ht) hj'
  have hpd : ((range P : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun t => Ioc (a t) (b t)) := by
    intro s hs t ht hst
    rw [coe_range, Set.mem_Iio] at hs ht
    rw [Function.onFun, disjoint_left]
    intro j h1 h2
    rw [mem_Ioc] at h1 h2
    rcases lt_or_gt_of_ne hst with h | h
    · have := hdisj s hs t ht h
      omega
    · have := hdisj t ht s hs h
      omega
  have h1 : ∀ h, ∏ j ∈ Ioc m N, ‖fac θ r p q h j‖ ^ 2
      ≤ ∏ t ∈ range P, ∏ j ∈ Ioc (a t) (b t), ‖fac θ r p q h j‖ ^ 2 := by
    intro h
    rw [← prod_biUnion hpd, ← hU, ← prod_sdiff hUsub]
    refine mul_le_of_le_one_left (prod_nonneg (fun _ _ => sq_nonneg _)) ?_
    refine prod_le_one₀ (fun _ _ => sq_nonneg _) (fun j _ => ?_)
    have := norm_mean_le_one (J θ r p j) (((h * Q p j : ℕ) : ℝ) / q)
    exact pow_le_one₀ (norm_nonneg _) this
  have h2 := holder_prod (range q) (range P) ⟨0, mem_range.mpr hP⟩
    (fun t h => ∏ j ∈ Ioc (a t) (b t), ‖fac θ r p q h j‖ ^ 2)
    (fun _ _ _ _ => prod_nonneg (fun _ _ => sq_nonneg _))
  rw [card_range] at h2
  have h3 : ∀ t ∈ range P,
      (∑ h ∈ range q, (∏ j ∈ Ioc (a t) (b t), ‖fac θ r p q h j‖ ^ 2) ^ P) ^ ((P : ℝ)⁻¹)
        ≤ K ^ (((b t - a t : ℕ) : ℝ) / P) := by
    intro t ht
    rw [mem_range] at ht
    have h4 := group_sum θ r ρ p q (a t) (b t) P hp hr0 hr hρ hP hcop (hab t ht) (hbig t ht)
      (fun j hj => hT j (hsub t ht hj)) (fun j hj => hfac j (hsub t ht hj))
    rw [← hK] at h4
    have h5 := rpow_le_rpow (sum_nonneg (fun _ _ => pow_nonneg
      (prod_nonneg (fun _ _ => sq_nonneg _)) _)) h4 (inv_nonneg.mpr (Nat.cast_nonneg P))
    refine le_trans h5 (le_of_eq ?_)
    rw [← rpow_natCast, ← rpow_mul hK0.le, div_eq_mul_inv]
  refine le_trans (sum_le_sum (fun h _ => h1 h)) (le_trans h2 ?_)
  refine le_trans (prod_le_prod₀ (fun t _ => rpow_nonneg (sum_nonneg (fun _ _ => pow_nonneg
    (prod_nonneg (fun _ _ => sq_nonneg _)) _)) _) h3) (le_of_eq ?_)
  rw [← rpow_sum_of_pos hK0, ← sum_div, Nat.cast_sum]

/-- **The distance for the ball.** -/
theorem holder_E (θ : ℕ → ℝ) (r ρ : ℝ) (p q m N : ℕ) [NeZero q] (hp : 0 < p) (hr0 : 0 < r)
    (hr : r < 1 / 2) (hρ : 0 ≤ ρ) (hcop : Nat.Coprime p q) (hmN : m ≤ N)
    (hbase : (ball θ r p m).Nonempty) (P : ℕ) (hP : 1 ≤ P) (a b : ℕ → ℕ)
    (hab : ∀ t < P, a t < b t) (hin : ∀ t < P, m ≤ a t ∧ b t ≤ N)
    (hdisj : ∀ s < P, ∀ t < P, s < t → b s ≤ a t)
    (hbig : ∀ t < P, q ≤ W p (a t) (b t + 1))
    (hT : ∀ j ∈ Ioc m N, 1 < r * (T p j : ℝ))
    (hfac : ∀ j ∈ Ioc m N, ∀ x : ℝ, 1 / (2 * (T p j : ℝ)) ≤ nd x → ‖mean (J θ r p j) x‖ ≤ ρ) :
    E (ball θ r p N) q
      ≤ √((1 + 10 * ρ ^ (2 * P - 2) / r ^ 2)
            ^ (((∑ t ∈ range P, (b t - a t) : ℕ) : ℝ) / P) - 1) + beta r p m N := by
  refine le_trans (certificate θ r p m N hp hr hmN hbase hT) (add_le_add ?_ le_rfl)
  refine Real.sqrt_le_sqrt (sub_le_sub_right ?_ 1)
  set S := ThreePrimesAllBlocksM54.ext θ r p {0} m (N - m) with hS
  have hb0 : ∀ x ∈ ({0} : Finset ℕ), x < Q p (m + 1) := by
    intro x hx
    rw [mem_singleton] at hx
    rw [hx]
    exact Q_pos hp
  have hmi : m + (N - m) = N := by omega
  have hPars := parseval q (fun a => prR S q a)
  rw [sum_congr rfl (fun h _ => by rw [sum_prR_e S q h])] at hPars
  rw [← hPars]
  have hhat : ∀ h, ‖hat S q h‖ ^ 2 = ∏ j ∈ Ioc m N, ‖fac θ r p q h j‖ ^ 2 := by
    intro h
    rw [hS, hat_ext hp hb0, hmi]
    have : hat ({0} : Finset ℕ) q h = 1 := by
      simp [hat, mean, e_zero]
    rw [this, one_mul, norm_prod, ← prod_pow]
  rw [sum_congr rfl (fun h _ => hhat h)]
  exact holder_bound θ r ρ p q m N hp hr0 hr hρ hcop P hP a b hab hin hdisj hbig
    (fun j hj => (hT j hj).le) hfac

/-! ### Choosing the groups -/

/-- the greedy boundaries: the next one is the least `b` with `b^2 ≥ a^2 + L` -/
def gA (m L : ℕ) : ℕ → ℕ
  | 0 => m
  | t + 1 => Nat.sqrt (gA m L t ^ 2 + L - 1) + 1

lemma gA_step (m L t : ℕ) (hL : 1 ≤ L) : gA m L t ^ 2 + L ≤ gA m L (t + 1) ^ 2 := by
  have h := Nat.lt_succ_sqrt' (gA m L t ^ 2 + L - 1)
  rw [Nat.succ_eq_add_one] at h
  change gA m L t ^ 2 + L - 1 < gA m L (t + 1) ^ 2 at h
  omega

lemma gA_lt (m L t : ℕ) (hL : 1 ≤ L) : gA m L t < gA m L (t + 1) := by
  have h := gA_step m L t hL
  have h1 : gA m L t ^ 2 < gA m L (t + 1) ^ 2 := by omega
  exact (Nat.pow_lt_pow_iff_left two_ne_zero).mp h1

lemma gA_mono (m L : ℕ) (hL : 1 ≤ L) : Monotone (gA m L) :=
  monotone_nat_of_le_succ (fun t => (gA_lt m L t hL).le)

lemma gA_bound (m L N P : ℕ) (hL : 1 ≤ L) (hroom : m ^ 2 + P * (L + 2 * N) ≤ N ^ 2) :
    ∀ t ≤ P, gA m L t ≤ N ∧ gA m L t ^ 2 ≤ m ^ 2 + t * (L + 2 * N) := by
  intro t
  induction t with
  | zero =>
    intro _
    have h1 : m ^ 2 ≤ N ^ 2 := le_trans (Nat.le_add_right _ _) hroom
    exact ⟨(Nat.pow_le_pow_iff_left two_ne_zero).mp h1, by simp [gA]⟩
  | succ t ih =>
    intro ht
    obtain ⟨h1, h2⟩ := ih (by omega)
    set a := gA m L t with ha
    set s := Nat.sqrt (a ^ 2 + L - 1) with hs
    have hnext : gA m L (t + 1) = s + 1 := by rw [hs, ha]; rfl
    have h3 : s ^ 2 ≤ a ^ 2 + L - 1 := Nat.sqrt_le' _
    have h4 : (t + 1) * (L + 2 * N) ≤ P * (L + 2 * N) := Nat.mul_le_mul_right _ ht
    have h5 : (t + 1) * (L + 2 * N) = t * (L + 2 * N) + (L + 2 * N) := by ring
    have h6 : s ^ 2 < N ^ 2 := by omega
    have h7 : s < N := (Nat.pow_lt_pow_iff_left two_ne_zero).mp h6
    refine ⟨by omega, ?_⟩
    rw [hnext]
    have h8 : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
    omega

lemma W_eq (p a b : ℕ) (h : a ≤ b) : W p a (b + 1) = p ^ (b ^ 2 - a ^ 2) := by
  induction b, h using Nat.le_induction with
  | base => simp [W]
  | succ b hb ih =>
    rw [W_succ p a (b + 1) (by omega), ih, T, ← pow_add]
    congr 1
    have h1 : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
    have h2 : (b + 1) ^ 2 = b ^ 2 + 2 * b + 1 := by ring
    omega

/-- **Hölder bound with the groups chosen.** -/
theorem holder_count (θ : ℕ → ℝ) (r ρ : ℝ) (p q m N L P : ℕ) [NeZero q] (hp : 2 ≤ p) (hr0 : 0 < r)
    (hr : r < 1 / 2) (hρ : 0 ≤ ρ) (hcop : Nat.Coprime p q) (hL : 1 ≤ L) (hqL : q ≤ p ^ L)
    (hP : 1 ≤ P) (hroom : m ^ 2 + P * (L + 2 * N) ≤ N ^ 2) (hbase : (ball θ r p m).Nonempty)
    (hT : ∀ j ∈ Ioc m N, 2 ≤ r * (T p j : ℝ))
    (hfac : ∀ j ∈ Ioc m N, ∀ x : ℝ, 1 / (2 * (T p j : ℝ)) ≤ nd x → ‖mean (J θ r p j) x‖ ≤ ρ) :
    E (ball θ r p N) q
      ≤ √(exp (10 * ρ ^ (2 * P - 2) / r ^ 2 * N / P) - 1) + beta r p m N := by
  have hp0 : 0 < p := by omega
  have hmN : m ≤ N := (Nat.pow_le_pow_iff_left two_ne_zero).mp
    (le_trans (Nat.le_add_right _ _) hroom)
  set a : ℕ → ℕ := fun t => gA m L t with ha
  set b : ℕ → ℕ := fun t => gA m L (t + 1) with hb
  have hmono := gA_mono m L hL
  have hm_le : ∀ t, m ≤ gA m L t := fun t => hmono (Nat.zero_le t)
  have hbig : ∀ t < P, q ≤ W p (a t) (b t + 1) := by
    intro t _
    rw [ha, hb]
    simp only
    rw [W_eq p _ _ (gA_lt m L t hL).le]
    refine le_trans hqL (Nat.pow_le_pow_right hp0 ?_)
    have := gA_step m L t hL
    omega
  have h := holder_E θ r ρ p q m N hp0 hr0 hr hρ hcop hmN hbase P hP a b
    (fun t _ => gA_lt m L t hL)
    (fun t ht => ⟨hm_le t, (gA_bound m L N P hL hroom (t + 1) (by omega)).1⟩)
    (fun s _ t _ hst => hmono (by omega))
    hbig (fun j hj => lt_of_lt_of_le one_lt_two (hT j hj)) hfac
  refine le_trans h (add_le_add (Real.sqrt_le_sqrt (sub_le_sub_right ?_ 1)) le_rfl)
  set κ : ℝ := 10 * ρ ^ (2 * P - 2) / r ^ 2 with hκ
  have hκ0 : 0 ≤ κ := div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hρ _)) (sq_nonneg _)
  set n := ∑ t ∈ range P, (b t - a t) with hn
  have hnN : n ≤ N := by
    rw [hn, ha, hb]
    simp only
    rw [sum_range_tsub hmono]
    exact le_trans (Nat.sub_le _ _) (gA_bound m L N P hL hroom P le_rfl).1
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have h1 : (0 : ℝ) < 1 + κ := by linarith
  rw [rpow_def_of_pos h1]
  refine exp_le_exp.mpr ?_
  have h2 : log (1 + κ) ≤ κ := by
    have := log_le_sub_one_of_pos h1
    linarith
  have h3 : (n : ℝ) / P ≤ (N : ℝ) / P :=
    div_le_div_of_nonneg_right (by exact_mod_cast hnN) hPr.le
  have h4 := mul_le_mul h2 h3 (div_nonneg (Nat.cast_nonneg _) hPr.le) hκ0
  rwa [mul_div_assoc]

/-! ### Limits -/

lemma eventually_level (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) :
    ∀ᶠ j : ℕ in atTop, 2 ≤ r * (T p j : ℝ) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt h1).eventually_ge_atTop (2 / r),
    eventually_ge_atTop 1] with j hj hj1
  have h2 : (p : ℝ) ^ j ≤ (T p j : ℝ) := by
    have : p ^ j ≤ T p j := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast this
  rw [div_le_iff₀ hr0] at hj
  have := mul_le_mul_of_nonneg_left h2 hr0.le
  linarith

lemma moduli_length (p q : ℕ) [NeZero q] (hp : 2 ≤ p) :
    ∃ L : ℕ, 1 ≤ L ∧ q ≤ p ^ L ∧ (L : ℝ) ≤ logb p q + 1 := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hp0 : (0 : ℝ) < p := lt_trans one_pos h1
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hM : 0 ≤ logb p q := logb_nonneg h1 hq1
  refine ⟨max 1 ⌈logb p q⌉₊, le_max_left _ _, ?_, ?_⟩
  · have h2 : logb p q ≤ ((max 1 ⌈logb p q⌉₊ : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
    have h3 := rpow_le_rpow_of_exponent_le h1.le h2
    rw [rpow_logb hp0 h1.ne' hq, rpow_natCast] at h3
    exact_mod_cast h3
  · rw [Nat.cast_max]
    refine max_le (by push_cast; linarith) (Nat.ceil_lt_add_one hM).le

lemma rho_pow (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) : ρ ^ n = exp (-(n : ℝ) * log (1 / ρ)) := by
  rw [one_div, log_inv, neg_mul_neg, exp_nat_mul, exp_log hρ]

lemma kappa_eq (r ρ : ℝ) (hr : 0 < r) (hρ : 0 < ρ) (P : ℕ) (hP : 1 ≤ P) :
    10 * ρ ^ (2 * P - 2) / r ^ 2 = 10 / (r ^ 2 * ρ ^ 2) * ρ ^ (2 * P) := by
  have e : 2 * P = (2 * P - 2) + 2 := by omega
  have a1 : r ≠ 0 := hr.ne'
  have a2 : ρ ≠ 0 := hρ.ne'
  conv_rhs => rw [e, pow_add]
  field_simp

lemma sqrt_exp_sub_one_le (x y : ℝ) (hxy : x ≤ y) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    √(exp x - 1) ≤ √(2 * y) := by
  refine Real.sqrt_le_sqrt ?_
  have h1 := abs_exp_sub_one_le (x := y) (abs_le.mpr ⟨by linarith, hy1⟩)
  rw [abs_of_nonneg hy0] at h1
  have h2 := le_abs_self (exp y - 1)
  have h3 := exp_le_exp.mpr hxy
  linarith

set_option maxHeartbeats 1000000 in
/-- **A power saving in the length gives a stretched exponential rate.** -/
theorem power_decay_of (r ρ : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (Θ : (ℕ → ℝ) → Prop)
    (hne : ∀ θ, Θ θ → ∀ n, (ball θ r p n).Nonempty)
    (hfac : ∀ᶠ j : ℕ in atTop, ∀ θ, Θ θ → ∀ x : ℝ, 1 / (2 * (T p j : ℝ)) ≤ nd x →
      ‖mean (J θ r p j) x‖ ≤ ρ)
    (δ C : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 0 < C) :
    ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧ ∀ θ, Θ θ → ∀ (N q : ℕ) [NeZero q], Nat.Coprime p q →
      logb p q ≤ C * (N : ℝ) ^ (2 - δ) → E (ball θ r p N) q ≤ C' * exp (-c' * (N : ℝ) ^ δ) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hp0r : (0 : ℝ) < p := lt_trans one_pos hp1
  set lam := log (1 / ρ) with hlam
  have hlam0 : 0 < lam := log_pos (by rw [lt_div_iff₀ hρ0]; linarith)
  set D := C + 3 with hD
  have hD0 : 0 < D := by linarith
  set c1 := lam / (2 * D) with hc1
  have hc10 : 0 < c1 := div_pos hlam0 (by linarith)
  set A : ℝ := 10 / (r ^ 2 * ρ ^ 2) with hA
  have hA0 : 0 < A := div_pos (by norm_num) (mul_pos (pow_pos hr0 _) (pow_pos hρ0 _))
  have hpinv : (p : ℝ)⁻¹ ^ 2 < 1 :=
    pow_lt_one₀ (inv_nonneg.mpr hp0r.le) (inv_lt_one_of_one_lt₀ hp1) two_ne_zero
  set Aβ : ℝ := 4 / (r * (1 - (p : ℝ)⁻¹ ^ 2)) with hAβ
  have hAβ0 : 0 < Aβ := div_pos (by norm_num) (mul_pos hr0 (by linarith))
  set c' := min (c1 / 4) (log p) with hc'
  have hc'0 : 0 < c' := lt_min (by linarith) (log_pos hp1)
  obtain ⟨j0, hj0⟩ := eventually_atTop.mp (hfac.and (eventually_level r p hp hr0))
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  have h3 : ∀ᶠ N : ℕ in atTop, (N : ℝ) * exp (-(c1 / 2) * (N : ℝ) ^ δ) ≤ 1 := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / δ) (c1 / 2)
      (by linarith)).comp hpow
    filter_upwards [h.eventually_le_const one_pos] with N hN
    have e : ((N : ℝ) ^ δ) ^ (1 / δ) = N := by
      rw [← rpow_mul (Nat.cast_nonneg N), mul_one_div_cancel hδ.ne', rpow_one]
    simpa only [Function.comp, e] using hN
  have h4 : ∀ᶠ N : ℕ in atTop, A * exp (-(c1 / 2) * (N : ℝ) ^ δ) ≤ 1 := by
    have h := tendsto_exp_neg_atTop_nhds_zero.comp (hpow.const_mul_atTop (by linarith : 0 < c1 / 2))
    filter_upwards [h.eventually_le_const (one_div_pos.mpr hA0)] with N hN
    simp only [Function.comp] at hN
    rw [le_div_iff₀ hA0, mul_comm, ← neg_mul] at hN
    exact hN
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp ((eventually_ge_atTop (max (2 * j0) 4)).and
    ((hpow.eventually_ge_atTop (4 * D)).and (h3.and h4)))
  set C1 := √(2 * A) + Aβ with hC1
  have hC10 : 0 < C1 := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hAβ0
  refine ⟨max C1 (2 * exp (c' * (N0 : ℝ) ^ δ)), c', lt_max_of_lt_left hC10, hc'0,
    fun θ hθ N q _ hcop hq => ?_⟩
  rcases lt_or_ge N N0 with hsmall | hbig
  · refine le_trans (E_le_two _ _) ?_
    have h1 : (N : ℝ) ^ δ ≤ (N0 : ℝ) ^ δ :=
      rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hsmall.le) hδ.le
    have h2 : 1 ≤ exp (c' * (N0 : ℝ) ^ δ) * exp (-c' * (N : ℝ) ^ δ) := by
      rw [← exp_add]
      refine one_le_exp ?_
      have := mul_le_mul_of_nonneg_left h1 hc'0.le
      linarith
    calc (2 : ℝ) ≤ 2 * (exp (c' * (N0 : ℝ) ^ δ) * exp (-c' * (N : ℝ) ^ δ)) := by linarith
      _ = 2 * exp (c' * (N0 : ℝ) ^ δ) * exp (-c' * (N : ℝ) ^ δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le
  obtain ⟨hNa, hNb, hNc, hNd⟩ := hN0 N hbig
  have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hNa
  have hNj : 2 * j0 ≤ N := le_trans (le_max_left _ _) hNa
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0r : (0 : ℝ) < N := by linarith
  set m := (N + 1) / 2 with hm
  set y := (N : ℝ) ^ δ with hy
  have hy0 : 0 ≤ y := rpow_nonneg hN0r.le _
  set P := ⌊y / (2 * D)⌋₊ with hPdef
  have h2D : 0 < 2 * D := by linarith
  have hyD : 2 ≤ y / (2 * D) := by
    rw [le_div_iff₀ h2D]
    linarith
  have hP1 : 1 ≤ P := Nat.le_floor (by push_cast; linarith)
  have hPle : (P : ℝ) ≤ y / (2 * D) := Nat.floor_le (by linarith)
  have hPge : y / (4 * D) ≤ (P : ℝ) := by
    have h1 := Nat.lt_floor_add_one (y / (2 * D))
    rw [← hPdef] at h1
    have e : y / (4 * D) = y / (2 * D) / 2 := by
      field_simp
      ring
    rw [e]
    linarith
  obtain ⟨L, hL1, hqL, hLle⟩ := moduli_length p q hp
  have hz : (N : ℝ) ≤ (N : ℝ) ^ (2 - δ) := by
    have h := rpow_le_rpow_of_exponent_le hN1 (show (1 : ℝ) ≤ 2 - δ by linarith)
    rwa [rpow_one] at h
  have hLN : (L : ℝ) + 2 * N ≤ D * (N : ℝ) ^ (2 - δ) := by
    have e : D * (N : ℝ) ^ (2 - δ) = C * (N : ℝ) ^ (2 - δ) + 3 * (N : ℝ) ^ (2 - δ) := by
      rw [hD]
      ring
    linarith
  have hroom : m ^ 2 + P * (L + 2 * N) ≤ N ^ 2 := by
    have hmr : (m : ℝ) ≤ 5 * N / 8 := by
      have h1 : 2 * m ≤ N + 1 := by omega
      have h2 : 2 * (m : ℝ) ≤ N + 1 := by exact_mod_cast h1
      linarith
    have h1 : (m : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 / 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg m) hmr 2
      nlinarith
    have h2 : (P : ℝ) * ((L : ℝ) + 2 * N) ≤ y / (2 * D) * (D * (N : ℝ) ^ (2 - δ)) :=
      mul_le_mul hPle hLN (by positivity) (by linarith)
    have h5 : y * (N : ℝ) ^ (2 - δ) = (N : ℝ) ^ 2 := by
      rw [hy, ← rpow_add hN0r, show δ + (2 - δ) = ((2 : ℕ) : ℝ) by push_cast; ring, rpow_natCast]
    have h6 : y / (2 * D) * (D * (N : ℝ) ^ (2 - δ)) = (N : ℝ) ^ 2 / 2 := by
      rw [← h5]
      have : D ≠ 0 := hD0.ne'
      field_simp
    have h7 : (m : ℝ) ^ 2 + (P : ℝ) * ((L : ℝ) + 2 * N) ≤ (N : ℝ) ^ 2 := by linarith
    exact_mod_cast h7
  have hlev : ∀ j, m < j → j0 ≤ j := fun j hj => by omega
  have hmN : m ≤ N := by omega
  have hE := holder_count θ r ρ p q m N L P hp hr0 hr hρ0.le hcop hL1 hqL hP1 hroom (hne θ hθ m)
    (fun j hj => (hj0 j (hlev j (mem_Ioc.mp hj).1)).2)
    (fun j hj => (hj0 j (hlev j (mem_Ioc.mp hj).1)).1 θ hθ)
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  have hkap : 10 * ρ ^ (2 * P - 2) / r ^ 2 ≤ A * exp (-c1 * y) := by
    rw [kappa_eq r ρ hr0 hρ0 P hP1, ← hA, rho_pow ρ hρ0, ← hlam]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hA0.le
    have h1 := mul_le_mul_of_nonneg_right hPge (show 0 ≤ 2 * lam by linarith)
    have e : y / (4 * D) * (2 * lam) = c1 * y := by
      rw [hc1]
      field_simp
      ring
    push_cast
    linarith
  set x := A * exp (-(c1 / 2) * y) with hx
  have hx0 : 0 ≤ x := mul_nonneg hA0.le (exp_pos _).le
  have harg : 10 * ρ ^ (2 * P - 2) / r ^ 2 * N / P ≤ x := by
    set κ := 10 * ρ ^ (2 * P - 2) / r ^ 2 with hκ
    have hκ0 : 0 ≤ κ := div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hρ0.le _)) (sq_nonneg _)
    have h1 : κ * N / P ≤ κ * N := div_le_self (mul_nonneg hκ0 hN0r.le) hPr
    have h2 : κ * N ≤ A * exp (-c1 * y) * N := mul_le_mul_of_nonneg_right hkap hN0r.le
    have e : A * exp (-c1 * y) * N = x * ((N : ℝ) * exp (-(c1 / 2) * y)) := by
      have e2 : exp (-c1 * y) = exp (-(c1 / 2) * y) * exp (-(c1 / 2) * y) := by
        rw [← exp_add]
        congr 1
        ring
      rw [e2, hx]
      ring
    have h3 : x * ((N : ℝ) * exp (-(c1 / 2) * y)) ≤ x := mul_le_of_le_one_right hx0 hNc
    linarith
  have hsq : √(exp (10 * ρ ^ (2 * P - 2) / r ^ 2 * N / P) - 1)
      ≤ √(2 * A) * exp (-c' * y) := by
    refine le_trans (sqrt_exp_sub_one_le _ x harg hx0 hNd) ?_
    have e : 2 * x = (2 * A) * (exp (-(c1 / 4) * y)) ^ 2 := by
      rw [hx, sq, ← exp_add, mul_assoc]
      congr 3
      ring
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (exp_pos _).le]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
    have := mul_le_mul_of_nonneg_right (min_le_left (c1 / 4) (log p)) hy0
    rw [← hc'] at this
    linarith
  have hbeta : beta r p m N ≤ Aβ * exp (-c' * y) := by
    refine le_trans (beta_le_geom r p m N hp hr0 hmN
      (hj0 (m + 1) (hlev _ (Nat.lt_succ_self m))).2) ?_
    have e : 4 * (p : ℝ)⁻¹ ^ (2 * m + 1) / (r * (1 - (p : ℝ)⁻¹ ^ 2))
        = Aβ * (p : ℝ)⁻¹ ^ (2 * m + 1) := by
      rw [hAβ]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hAβ0.le
    have h1 : (p : ℝ)⁻¹ ^ (2 * m + 1) ≤ (p : ℝ)⁻¹ ^ N :=
      pow_le_pow_of_le_one (inv_nonneg.mpr hp0r.le) (inv_lt_one_of_one_lt₀ hp1).le (by omega)
    refine le_trans h1 ?_
    rw [rho_pow _ (inv_pos.mpr hp0r), one_div, inv_inv]
    refine exp_le_exp.mpr ?_
    have hyN : y ≤ N := by
      have h := rpow_le_rpow_of_exponent_le hN1 hδ1
      rwa [rpow_one] at h
    have h2 := mul_le_mul (min_le_right (c1 / 4) (log p)) hyN hy0 (log_pos hp1).le
    rw [← hc'] at h2
    linarith
  refine le_trans hE (le_trans (add_le_add hsq hbeta) ?_)
  rw [← add_mul, ← hC1]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le

set_option maxHeartbeats 1000000 in
/-- **Moduli up to `p^(c N^2 / log N)`.** -/
theorem log_limit_of (r ρ : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (Θ : (ℕ → ℝ) → Prop)
    (hne : ∀ θ, Θ θ → ∀ n, (ball θ r p n).Nonempty)
    (hfac : ∀ᶠ j : ℕ in atTop, ∀ θ, Θ θ → ∀ x : ℝ, 1 / (2 * (T p j : ℝ)) ≤ nd x →
      ‖mean (J θ r p j) x‖ ≤ ρ)
    (c : ℝ) (hc0 : 0 < c) (hc : c < 2 * log (1 / ρ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ θ, Θ θ → ∀ (q : ℕ) [NeZero q], Nat.Coprime p q →
      logb p q ≤ c * (N : ℝ) ^ 2 / log N → E (ball θ r p N) q ≤ ε := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hp0r : (0 : ℝ) < p := lt_trans one_pos hp1
  set lam := log (1 / ρ) with hlam
  have hlam0 : 0 < lam := log_pos (by rw [lt_div_iff₀ hρ0]; linarith)
  set γ := (1 / (2 * lam) + 1 / c) / 2 with hγ
  have hlt : 1 / (2 * lam) < 1 / c := one_div_lt_one_div_of_lt hc0 hc
  have hγ0 : 0 < γ := by
    have : 0 < 1 / (2 * lam) := one_div_pos.mpr (by linarith)
    rw [hγ]
    linarith
  have hγc : γ * c < 1 := by
    have h1 : γ < 1 / c := by
      rw [hγ]
      linarith
    rwa [lt_div_iff₀ hc0] at h1
  have hγl : 1 < γ * (2 * lam) := by
    have h1 : 1 / (2 * lam) < γ := by
      rw [hγ]
      linarith
    rwa [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * lam)] at h1
  set η := √((1 - γ * c) / 2) with hη
  have hη0 : 0 < η := Real.sqrt_pos.mpr (by linarith)
  have hη2 : η ^ 2 = (1 - γ * c) / 2 := Real.sq_sqrt (by linarith)
  set A : ℝ := 10 / (r ^ 2 * ρ ^ 2) with hA
  have hA0 : 0 < A := div_pos (by norm_num) (mul_pos (pow_pos hr0 _) (pow_pos hρ0 _))
  have hpinv : (p : ℝ)⁻¹ ^ 2 < 1 :=
    pow_lt_one₀ (inv_nonneg.mpr hp0r.le) (inv_lt_one_of_one_lt₀ hp1) two_ne_zero
  set Aβ : ℝ := 4 / (r * (1 - (p : ℝ)⁻¹ ^ 2)) with hAβ
  have hAβ0 : 0 < Aβ := div_pos (by norm_num) (mul_pos hr0 (by linarith))
  set τ := min 1 (ε ^ 2 / 8) with hτ
  have hτ0 : 0 < τ := lt_min one_pos (by positivity)
  obtain ⟨j0, hj0⟩ := eventually_atTop.mp (hfac.and (eventually_level r p hp hr0))
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hβk : ∀ᶠ k : ℕ in atTop, Aβ * (p : ℝ)⁻¹ ^ k ≤ ε / 2 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp0r.le)
      (inv_lt_one_of_one_lt₀ hp1)).const_mul Aβ
    rw [mul_zero] at h
    exact h.eventually_le_const (by linarith)
  obtain ⟨k0, hk0⟩ := eventually_atTop.mp hβk
  have hηN : Tendsto (fun N : ℕ => η * (N : ℝ)) atTop atTop := hcast.const_mul_atTop hη0
  have hlogN : Tendsto (fun N : ℕ => γ * log N) atTop atTop :=
    (tendsto_log_atTop.comp hcast).const_mul_atTop hγ0
  have hsmall : ∀ᶠ N : ℕ in atTop, log N ≤ η ^ 2 / (6 * γ) * N := by
    have hk : (0 : ℝ) < η ^ 2 / (6 * γ) := div_pos (pow_pos hη0 _) (by linarith)
    have h := (isLittleO_log_id_atTop.comp_tendsto hcast).bound hk
    filter_upwards [h, eventually_ge_atTop 1] with N hN h1
    simp only [Function.comp, id, Real.norm_eq_abs] at hN
    rw [Nat.abs_cast] at hN
    exact le_trans (le_abs_self _) hN
  have hdec : ∀ᶠ N : ℕ in atTop, A * exp (2 * lam) * (N : ℝ) ^ (-(γ * (2 * lam) - 1)) ≤ τ := by
    have h := ((tendsto_rpow_neg_atTop (show 0 < γ * (2 * lam) - 1 by linarith)).comp
      hcast).const_mul (A * exp (2 * lam))
    rw [mul_zero] at h
    exact h.eventually_le_const hτ0
  filter_upwards [eventually_ge_atTop 2, hηN.eventually_ge_atTop (max (j0 : ℝ) k0),
    hlogN.eventually_ge_atTop 2, hsmall, hcast.eventually_ge_atTop ((4 * η + 2) / η ^ 2), hdec]
    with N hN2 hNη hNlog hNsmall hNbig hNdec θ hθ q _ hcop hq
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0r : (0 : ℝ) < N := by linarith
  have hlog0 : 0 < log N := log_pos (by linarith)
  set m := ⌈η * (N : ℝ)⌉₊ with hm
  have hmge : η * N ≤ (m : ℝ) := Nat.le_ceil _
  have hmj : j0 ≤ m := by
    have h1 : (j0 : ℝ) ≤ m := le_trans (le_trans (le_max_left _ _) hNη) hmge
    exact_mod_cast h1
  have hmk : k0 ≤ m := by
    have h1 : (k0 : ℝ) ≤ m := le_trans (le_trans (le_max_right _ _) hNη) hmge
    exact_mod_cast h1
  set P := ⌊γ * log N⌋₊ with hPdef
  have hP1 : 1 ≤ P := Nat.le_floor (by push_cast; linarith)
  have hPle : (P : ℝ) ≤ γ * log N := Nat.floor_le (by linarith)
  have hPge : γ * log N - 1 ≤ (P : ℝ) := by
    have h1 := Nat.lt_floor_add_one (γ * log N)
    rw [← hPdef] at h1
    linarith
  obtain ⟨L, hL1, hqL, hLle⟩ := moduli_length p q hp
  have hroom : m ^ 2 + P * (L + 2 * N) ≤ N ^ 2 := by
    have hmle : (m : ℝ) ≤ η * N + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hη0.le hN0r.le)).le
    have h1 : (m : ℝ) ^ 2 ≤ (η * N + 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hmle 2
    have hLN : (L : ℝ) + 2 * N ≤ c * (N : ℝ) ^ 2 / log N + (2 * N + 1) := by linarith
    have h2 : (P : ℝ) * ((L : ℝ) + 2 * N)
        ≤ γ * log N * (c * (N : ℝ) ^ 2 / log N + (2 * N + 1)) :=
      mul_le_mul hPle hLN (by positivity) (by linarith)
    have h3 : γ * log N * (c * (N : ℝ) ^ 2 / log N + (2 * N + 1))
        = γ * c * (N : ℝ) ^ 2 + γ * log N * (2 * N + 1) := by
      have : log N ≠ 0 := hlog0.ne'
      field_simp
    have h4 : γ * log N * (2 * N + 1) ≤ η ^ 2 * (N : ℝ) ^ 2 / 2 := by
      have h5 : γ * log N ≤ η ^ 2 * N / 6 := by
        have h6 := mul_le_mul_of_nonneg_left hNsmall hγ0.le
        have e : γ * (η ^ 2 / (6 * γ) * N) = η ^ 2 * N / 6 := by
          have : γ ≠ 0 := hγ0.ne'
          field_simp
        linarith
      have h7 := mul_le_mul h5 (show (2 : ℝ) * N + 1 ≤ 3 * N by linarith) (by linarith)
        (by positivity)
      have e : η ^ 2 * (N : ℝ) / 6 * (3 * N) = η ^ 2 * (N : ℝ) ^ 2 / 2 := by ring
      linarith
    have h8 : 2 * η * N + 1 ≤ η ^ 2 * (N : ℝ) ^ 2 / 2 := by
      have h9 : 4 * η + 2 ≤ η ^ 2 * N := by
        rw [div_le_iff₀ (pow_pos hη0 _)] at hNbig
        linarith
      have h10 := mul_le_mul_of_nonneg_right h9 hN0r.le
      have e : η ^ 2 * (N : ℝ) * N = η ^ 2 * (N : ℝ) ^ 2 := by ring
      linarith
    have e1 : (η * (N : ℝ) + 1) ^ 2 = η ^ 2 * (N : ℝ) ^ 2 + 2 * η * N + 1 := by ring
    have e2 : η ^ 2 * (N : ℝ) ^ 2 + η ^ 2 * (N : ℝ) ^ 2 + γ * c * (N : ℝ) ^ 2 = (N : ℝ) ^ 2 := by
      have e3 : γ * c = 1 - 2 * η ^ 2 := by linarith
      rw [e3]
      ring
    have h11 : (m : ℝ) ^ 2 + (P : ℝ) * ((L : ℝ) + 2 * N) ≤ (N : ℝ) ^ 2 := by linarith
    exact_mod_cast h11
  have hmN : m ≤ N := (Nat.pow_le_pow_iff_left two_ne_zero).mp
    (le_trans (Nat.le_add_right _ _) hroom)
  have hlev : ∀ j, m < j → j0 ≤ j := fun j hj => by omega
  have hE := holder_count θ r ρ p q m N L P hp hr0 hr hρ0.le hcop hL1 hqL hP1 hroom (hne θ hθ m)
    (fun j hj => (hj0 j (hlev j (mem_Ioc.mp hj).1)).2)
    (fun j hj => (hj0 j (hlev j (mem_Ioc.mp hj).1)).1 θ hθ)
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  have harg : 10 * ρ ^ (2 * P - 2) / r ^ 2 * N / P ≤ τ := by
    set κ := 10 * ρ ^ (2 * P - 2) / r ^ 2 with hκ
    have hκ0 : 0 ≤ κ := div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hρ0.le _)) (sq_nonneg _)
    have h1 : κ * N / P ≤ κ * N := div_le_self (mul_nonneg hκ0 hN0r.le) hPr
    have hkap : κ ≤ A * (exp (2 * lam) * (N : ℝ) ^ (-(γ * (2 * lam)))) := by
      rw [hκ, kappa_eq r ρ hr0 hρ0 P hP1, ← hA, rho_pow ρ hρ0, ← hlam, rpow_def_of_pos hN0r,
        ← exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hA0.le
      have h2 := mul_le_mul_of_nonneg_right hPge (show 0 ≤ 2 * lam by linarith)
      have e1 : (γ * log N - 1) * (2 * lam) = log N * (γ * (2 * lam)) - 2 * lam := by ring
      have e2 : log N * -(γ * (2 * lam)) = -(log N * (γ * (2 * lam))) := by ring
      push_cast
      linarith
    have h2 := mul_le_mul_of_nonneg_right hkap hN0r.le
    have e : A * (exp (2 * lam) * (N : ℝ) ^ (-(γ * (2 * lam)))) * N
        = A * exp (2 * lam) * (N : ℝ) ^ (-(γ * (2 * lam) - 1)) := by
      have e2 : (N : ℝ) ^ (-(γ * (2 * lam) - 1)) = (N : ℝ) ^ (-(γ * (2 * lam))) * N := by
        rw [show -(γ * (2 * lam) - 1) = -(γ * (2 * lam)) + 1 by ring, rpow_add hN0r, rpow_one]
      rw [e2]
      ring
    linarith
  have hsq : √(exp (10 * ρ ^ (2 * P - 2) / r ^ 2 * N / P) - 1) ≤ ε / 2 := by
    refine le_trans (sqrt_exp_sub_one_le _ τ harg hτ0.le (min_le_left _ _)) ?_
    have h1 : 2 * τ ≤ (ε / 2) ^ 2 := by
      have h2 : τ ≤ ε ^ 2 / 8 := min_le_right _ _
      nlinarith
    refine le_trans (Real.sqrt_le_sqrt h1) (le_of_eq (Real.sqrt_sq (by linarith)))
  have hbeta : beta r p m N ≤ ε / 2 := by
    refine le_trans (beta_le_geom r p m N hp hr0 hmN
      (hj0 (m + 1) (hlev _ (Nat.lt_succ_self m))).2) ?_
    have e : 4 * (p : ℝ)⁻¹ ^ (2 * m + 1) / (r * (1 - (p : ℝ)⁻¹ ^ 2))
        = Aβ * (p : ℝ)⁻¹ ^ (2 * m + 1) := by
      rw [hAβ]
      ring
    rw [e]
    exact hk0 (2 * m + 1) (by omega)
  linarith

/-! ### The two families of targets -/

/-- power saving, uniformly over all targets of a `Block` -/
theorem power_decay (r ρ : ℝ) (p : ℕ) (P : Params r p ρ) (δ C : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hC : 0 < C) :
    ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧ ∀ θ, Block θ r p ρ → ∀ (N q : ℕ) [NeZero q], Nat.Coprime p q →
      logb p q ≤ C * (N : ℝ) ^ (2 - δ) → E (ball θ r p N) q ≤ C' * exp (-c' * (N : ℝ) ^ δ) :=
  power_decay_of r ρ p P.two_le P.pos P.lt_half P.rho_pos P.rho_lt (fun θ => Block θ r p ρ)
    (fun _ B n => B.nonempty n)
    (by
      filter_upwards [eventually_level r p P.two_le P.pos] with j hj θ B x hx
      exact B.factor j hj x hx)
    δ C hδ hδ1 hC

theorem log_limit (r ρ : ℝ) (p : ℕ) (P : Params r p ρ) (c : ℝ) (hc0 : 0 < c)
    (hc : c < 2 * log (1 / ρ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ θ, Block θ r p ρ → ∀ (q : ℕ) [NeZero q], Nat.Coprime p q →
      logb p q ≤ c * (N : ℝ) ^ 2 / log N → E (ball θ r p N) q ≤ ε :=
  log_limit_of r ρ p P.two_le P.pos P.lt_half P.rho_pos P.rho_lt (fun θ => Block θ r p ρ)
    (fun _ B n => B.nonempty n)
    (by
      filter_upwards [eventually_level r p P.two_le P.pos] with j hj θ B x hx
      exact B.factor j hj x hx)
    c hc0 hc ε hε

/-- targets `0`: every constant below `2 log(1/σ(r))` -/
theorem log_limit_sigma (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2) (c : ℝ)
    (hc0 : 0 < c) (hc : c < 2 * log (1 / sigma r)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ) [NeZero q], Nat.Coprime p q →
      logb p q ≤ c * (N : ℝ) ^ 2 / log N → E (ball (fun _ => 0) r p N) q ≤ ε := by
  have hσ0 := sigma_pos r hr0 hr
  have hσ1 := sigma_lt_one r hr0 hr
  have hbs := block_sigma r p hp hr0 hr
  set σ := sigma r with hσ
  clear_value σ
  have h1 : σ < exp (-c / 2) := by
    rw [one_div, log_inv] at hc
    have h2 : log σ < -c / 2 := by linarith
    have h3 := exp_lt_exp.mpr h2
    rwa [exp_log hσ0] at h3
  have h4 : exp (-c / 2) < 1 := exp_lt_one_iff.mpr (by linarith)
  set ρ := (σ + exp (-c / 2)) / 2 with hρ
  have hρ0 : 0 < ρ := by
    have := exp_pos (-c / 2)
    rw [hρ]
    linarith
  have hρ1 : ρ < 1 := by
    rw [hρ]
    linarith
  have hcρ : c < 2 * log (1 / ρ) := by
    have h5 : ρ < exp (-c / 2) := by
      rw [hρ]
      linarith
    have h6 := log_lt_log hρ0 h5
    rw [log_exp] at h6
    rw [one_div, log_inv]
    linarith
  have h := log_limit_of r ρ p hp hr0 hr hρ0 hρ1 (fun θ => θ = fun _ => 0)
    (fun θ hθ n => by
      subst hθ
      exact ⟨0, zero_mem_ball r p (by omega) hr0 n⟩)
    (by
      filter_upwards [hbs ρ (by rw [hρ]; linarith)] with j hj θ hθ x hx
      subst hθ
      exact hj x hx)
    c hc0 hcρ ε hε
  filter_upwards [h] with N hN q _ hcop hq
  exact hN _ rfl q hcop hq

/-- targets `0`, every `0 < r < 1/2`: the stretched exponential rate -/
theorem power_decay_zero (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2) (δ C : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 0 < C) :
    ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧ ∀ (N q : ℕ) [NeZero q], Nat.Coprime p q →
      logb p q ≤ C * (N : ℝ) ^ (2 - δ) →
        E (ball (fun _ => 0) r p N) q ≤ C' * exp (-c' * (N : ℝ) ^ δ) := by
  have B := block_zero r p hp hr0 hr
  obtain ⟨C', c', h1, h2, h⟩ := power_decay r _ p B.toParams δ C hδ hδ1 hC
  exact ⟨C', c', h1, h2, fun N q _ hcop hq => h _ B N q hcop hq⟩

end ThreePrimesHolderM65
