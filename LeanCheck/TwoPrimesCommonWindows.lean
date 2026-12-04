import LeanCheck.TwoPrimesCommonGrid

/-!
# TwoPrimes: above the critical ratio an empty window comes from the common grid

`all_equal`, `window_changes`, `window_nonzero`: Theorem 6.16 (a) of the article, which for bases
with no common prime contains Theorem 6.11 (a), with a height which does not depend on the number.
The subspace theorem is the **hypothesis** `SubspaceThm`.

The hypothesis `Above l R` says that `R` is above the critical ratio: for every division of the
bases into `k ≥ 2` blocks, the sum of the `λ` of the blocks minus `λ` of all the bases is less
than `(k - 1) R`.
-/

namespace TwoPrimesFlag

open Finset Real Filter TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

variable {s : ℕ}

/-- `λ` of the set of all the bases. -/
noncomputable def lamAll (l : Fin s → ℕ) : ℝ :=
  if h : (univ : Finset (Fin s)).Nonempty then lam l univ h else 0

/-- The greatest common divisor of all the powers at the height `Y`. -/
noncomputable def gAll (l : Fin s → ℕ) (Y : ℝ) : ℕ := gcdA l univ Y

/-- `R` is above the critical ratio. -/
def Above (l : Fin s → ℕ) (R : ℝ) : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ f : Fin s → Fin k, Function.Surjective f →
    (∑ t, lamB l f t) - lamAll l < ((k : ℝ) - 1) * R

lemma lam_nonneg (l : Fin s → ℕ) (A : Finset (Fin s)) (hA : A.Nonempty) : 0 ≤ lam l A hA :=
  sum_nonneg fun r _ => mul_nonneg (expoF_nonneg A hA r) (log_natCast_nonneg _)

lemma lam_le_one {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) (A : Finset (Fin s)) (hA : A.Nonempty) :
    lam l A hA ≤ 1 := by
  have hA' := hA
  obtain ⟨i, hi⟩ := hA'
  have hli : 0 < log (l i) := log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
  have h1 : lam l A hA ≤ ∑ r ∈ primes l, (((l i).factorization r : ℝ) / log (l i)) * log r :=
    sum_le_sum fun r _ => mul_le_mul_of_nonneg_right
      (inf'_le (fun i => ((l i).factorization r : ℝ) / log (l i)) hi) (log_natCast_nonneg _)
  refine h1.trans (le_of_eq ?_)
  have hsupp : (l i).factorization.support ⊆ primes l := by
    rw [Nat.support_factorization]
    intro r hr
    rw [Nat.mem_primeFactors] at hr
    exact prime_mem_primes hl hr.1 hr.2.1
  have h2 : log (l i) = ∑ r ∈ primes l, ((l i).factorization r : ℝ) * log r := by
    rw [log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ hsupp _ (fun r _ => by simp)]
  have h3 : ∑ r ∈ primes l, (((l i).factorization r : ℝ) / log (l i)) * log r
      = (∑ r ∈ primes l, ((l i).factorization r : ℝ) * log r) / log (l i) := by
    rw [sum_div]
    exact sum_congr rfl fun r _ => by ring
  rw [h3, ← h2, div_self hli.ne']

/-- A nonzero number of the lattice with the denominators of the height `Y` is not small. -/
lemma lattice_low {l L : ℕ} (hl : 2 ≤ l) (hL : L ≠ 0) {Y : ℝ} (hY : 0 ≤ Y) {x : ℚ}
    (h : InLat (L * l ^ ⌊Y / log l⌋₊) x) (hx : x ≠ 0) : exp (-Y) / L ≤ |(x : ℝ)| := by
  obtain ⟨z, hz⟩ := h
  have hlog : 0 < log (l : ℝ) := log_pos (by exact_mod_cast (show 1 < l by omega))
  have hlR : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hLR : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  set m := ⌊Y / log (l : ℝ)⌋₊ with hm
  have hd0 : (0 : ℝ) < (L : ℝ) * (l : ℝ) ^ m := mul_pos hLR (pow_pos hlR _)
  have hzR : (x : ℝ) * ((L : ℝ) * (l : ℝ) ^ m) = (z : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hz
    push_cast at this
    exact this
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hzR
    rcases mul_eq_zero.1 hzR with h1 | h1
    · exact hx (by exact_mod_cast h1)
    · exact hd0.ne' h1
  have h1 : (1 : ℝ) ≤ |(x : ℝ)| * ((L : ℝ) * (l : ℝ) ^ m) := by
    rw [← abs_of_pos hd0, ← abs_mul, hzR]
    exact_mod_cast Int.one_le_abs hz0
  have h2 : (l : ℝ) ^ m ≤ exp Y := by
    have h3 : (m : ℝ) * log l ≤ Y := (le_div_iff₀ hlog).1 (Nat.floor_le (div_nonneg hY hlog.le))
    rw [← exp_log (pow_pos hlR m), log_pow, exp_le_exp]
    exact h3
  rw [div_le_iff₀ hLR, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  refine h1.trans ?_
  have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg (x : ℝ)) hLR.le)
  calc |(x : ℝ)| * ((L : ℝ) * (l : ℝ) ^ m) = |(x : ℝ)| * L * (l : ℝ) ^ m := by ring
    _ ≤ |(x : ℝ)| * L * exp Y := this

/-- A number of the lattices of all the bases lies in the common grid. -/
lemma common_inLat {l : Fin s → ℕ} (hs : 0 < s) (L : ℕ) (Y : ℝ) {x : ℚ}
    (h : ∀ i, InLat (L * l i ^ ⌊Y / log (l i)⌋₊) x) : InLat (L * gAll l Y) x := by
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, mem_univ _⟩
  exact InLat.finset_gcd univ (fun i => l i ^ ⌊Y / log (l i)⌋₊) hne fun i _ => h i

set_option maxHeartbeats 800000 in
/-- Above the critical ratio, approximations with the denominators of one height are equal. -/
theorem all_equal (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s) (hST : SubspaceThm (primes l))
    (L : ℕ) (hL : L ≠ 0) (R : ℝ) (hR : 1 < R) (habove : Above l R) (P : ℝ) (hP : 0 ≤ P) :
    ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ ξ : ℝ, ∀ α : Fin s → ℚ,
      (∀ i, InLat (L * l i ^ ⌊Y / log (l i)⌋₊) (α i)) →
      (∀ i, |ξ - (α i : ℝ)| ≤ P * exp (-(R * Y))) → ∀ i j, α i = α j := by
  classical
  by_contra hcon
  push Not at hcon
  have hs0 : 0 < s := by omega
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs0⟩, mem_univ _⟩
  set i0 : Fin s := ⟨0, hs0⟩ with hi0
  choose Y hY ξ α hlat hclose i j hij using fun n : ℕ => hcon (n : ℝ)
  have hYt : Tendsto Y atTop atTop :=
    tendsto_atTop_mono hY tendsto_natCast_atTop_atTop
  have hY0 : ∀ n, 0 ≤ Y n := fun n => le_trans (Nat.cast_nonneg n) (hY n)
  have hLR : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.pos_of_ne_zero hL
  -- the nearest point of the common grid
  set g : ℕ → ℕ := fun n => gAll l (Y n) with hg
  have hg0 : ∀ n, 0 < g n := fun n => gcdA_pos hl univ hne (Y n)
  set β : ℕ → ℚ := fun n => (round (α n i0 * ((L * g n : ℕ) : ℚ)) : ℚ) / ((L * g n : ℕ) : ℚ) with hβ
  have hLg : ∀ n, ((L * g n : ℕ) : ℚ) ≠ 0 := fun n => by
    exact_mod_cast mul_ne_zero hL (hg0 n).ne'
  have hβlat : ∀ n, InLat (L * g n) (β n) := fun n =>
    ⟨round (α n i0 * ((L * g n : ℕ) : ℚ)), by
      simp only [hβ]
      rw [div_mul_cancel₀ _ (hLg n)]⟩
  have hβm : ∀ n t, InLat (L * l t ^ ⌊Y n / log (l t)⌋₊) (β n) := fun n t =>
    (hβlat n).mono (mul_dvd_mul_left L (gcdA_dvd l univ (Y n) (mem_univ t)))
  set γ : ℕ → Fin s → ℚ := fun n t => α n t - β n with hγ
  have hγlat : ∀ n t, InLat (L * l t ^ ⌊Y n / log (l t)⌋₊) (γ n t) := fun n t =>
    (hlat n t).sub (hβm n t)
  -- the constants
  obtain ⟨C0, hC0⟩ := log_gcdA hl (univ : Finset (Fin s)) hne
  set lc := lam l univ hne with hlc
  have hlc0 : 0 ≤ lc := lam_nonneg l univ hne
  have hlc1 : lc ≤ 1 := lam_le_one hl univ hne
  have hlcAll : lamAll l = lc := by rw [lamAll, dif_pos hne]
  have hgap : ∀ n, 1 / (g n : ℝ) ≤ exp (C0 - lc * Y n) := by
    intro n
    have h1 := (hC0 (Y n) (hY0 n)).1
    have hgR : (0 : ℝ) < g n := by exact_mod_cast hg0 n
    have h2 : exp (lc * Y n - C0) ≤ (g n : ℝ) := by
      rw [← exp_log hgR, exp_le_exp]; exact h1
    rw [show C0 - lc * Y n = -(lc * Y n - C0) by ring, exp_neg, one_div]
    exact inv_anti₀ (exp_pos _) h2
  set Mm : ℕ → ℝ := fun n => 2 * P * exp (-(R * Y n)) with hMm
  have hMmb : ∀ n a b, |(γ n a : ℝ) - γ n b| ≤ Mm n := by
    intro n a b
    have e : (γ n a : ℝ) - γ n b = (ξ n - α n b) - (ξ n - α n a) := by
      simp only [hγ, Rat.cast_sub]; ring
    rw [e]
    refine (abs_sub _ _).trans (le_trans (add_le_add (hclose n b) (hclose n a)) (le_of_eq ?_))
    simp only [hMm]; ring
  have hexpR : ∀ n, exp (-(R * Y n)) ≤ exp (-(lc * Y n)) := by
    intro n
    rw [exp_le_exp]
    have := mul_le_mul_of_nonneg_right (show lc ≤ R by linarith) (hY0 n)
    linarith
  set C2 : ℝ := exp C0 + 2 * P with hC2
  set Γ : ℕ → ℝ := fun n => C2 * exp (-(lc * Y n)) with hΓ
  have hΓb : ∀ n t, |(γ n t : ℝ)| ≤ Γ n := by
    intro n t
    have h1 : |(γ n i0 : ℝ)| ≤ exp C0 * exp (-(lc * Y n)) := by
      have hgR : (0 : ℝ) < g n := by exact_mod_cast hg0 n
      have hLgR : (0 : ℝ) < (L : ℝ) * g n := mul_pos hLR hgR
      have h2 : |α n i0 - β n| ≤ 1 / ((L * g n : ℕ) : ℚ) := by
        have h3 := abs_sub_round (α n i0 * ((L * g n : ℕ) : ℚ))
        have e : α n i0 - β n = (α n i0 * ((L * g n : ℕ) : ℚ)
            - round (α n i0 * ((L * g n : ℕ) : ℚ))) / ((L * g n : ℕ) : ℚ) := by
          simp only [hβ]
          rw [sub_div, mul_div_cancel_right₀ _ (hLg n)]
        have hpos : (0 : ℚ) < ((L * g n : ℕ) : ℚ) :=
          lt_of_le_of_ne (Nat.cast_nonneg _) (hLg n).symm
        rw [e, abs_div, abs_of_pos hpos]
        exact div_le_div_of_nonneg_right (le_trans h3 (by norm_num)) hpos.le
      have h4 : |(γ n i0 : ℝ)| ≤ 1 / ((L : ℝ) * g n) := by
        have := (Rat.cast_le (K := ℝ)).2 h2
        simpa only [hγ, Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
          Nat.cast_mul, Rat.cast_mul] using this
      refine h4.trans (le_trans (one_div_le_one_div_of_le hgR
        (le_mul_of_one_le_left hgR.le hL1)) ((hgap n).trans (le_of_eq ?_)))
      rw [← exp_add]; congr 1
    have h5 : |(γ n t : ℝ)| ≤ |(γ n i0 : ℝ)| + Mm n := by
      have h6 := hMmb n t i0
      have h7 := abs_sub_abs_le_abs_sub (γ n t : ℝ) (γ n i0)
      linarith
    have h8 : Mm n ≤ 2 * P * exp (-(lc * Y n)) :=
      mul_le_mul_of_nonneg_left (hexpR n) (by linarith)
    have e : Γ n = exp C0 * exp (-(lc * Y n)) + 2 * P * exp (-(lc * Y n)) := by
      simp only [hΓ, hC2]; ring
    linarith
  have hC20 : 0 ≤ C2 := by have := exp_pos C0; rw [hC2]; linarith
  have hΓC : ∀ n, Γ n ≤ C2 := by
    intro n
    have : exp (-(lc * Y n)) ≤ 1 := exp_le_one_iff.2 (by
      have := mul_nonneg hlc0 (hY0 n); linarith)
    exact le_trans (mul_le_mul_of_nonneg_left this hC20) (le_of_eq (mul_one _))
  have hγne : ∀ n, ∃ a b, γ n a ≠ γ n b := fun n =>
    ⟨i n, j n, fun h => hij n (by simpa only [hγ, sub_left_inj] using h)⟩
  -- the relations
  have hrel : ∀ c : Fin s → ℚ, (∃ᶠ n in atTop, ∑ t, c t * γ n t = 0) → ∑ t, c t = 0 := by
    intro c hc
    by_contra hsum
    set σ : ℝ := |((∑ t, c t : ℚ) : ℝ)| with hσ
    have hσ0 : 0 < σ := abs_pos.2 (by exact_mod_cast hsum)
    set A : ℝ := ∑ t, |(c t : ℝ)| with hA
    have hA0 : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
    set B : ℝ := A * (2 * P) / σ + 2 * P with hB
    have hB0 : 0 ≤ B := by
      have h1 : 0 ≤ A * (2 * P) / σ := div_nonneg (mul_nonneg hA0 (by linarith)) hσ0.le
      rw [hB]; linarith
    have htend : Tendsto (fun n => exp (-((R - 1) * Y n))) atTop (nhds 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (hYt.const_mul_atTop (by linarith))
    have hsmall : ∀ᶠ n in atTop, exp (-((R - 1) * Y n)) < 1 / ((B + 1) * L) :=
      htend.eventually_lt_const (one_div_pos.2 (mul_pos (by linarith) hLR))
    obtain ⟨n, hn, hnsmall⟩ := (hc.and_eventually hsmall).exists
    have hall : ∀ t, |(γ n t : ℝ)| ≤ B * exp (-(R * Y n)) := by
      intro t
      have h1 : (γ n i0 : ℝ) * ((∑ t, c t : ℚ) : ℝ)
          = ∑ t, (c t : ℝ) * ((γ n i0 : ℝ) - γ n t) := by
        have h2 : ∑ t, (c t : ℝ) * (γ n t : ℝ) = 0 := by exact_mod_cast hn
        rw [Rat.cast_sum, mul_sum]
        simp only [mul_sub, sum_sub_distrib, h2, sub_zero]
        exact sum_congr rfl fun t _ => by ring
      have h3 : |(γ n i0 : ℝ)| * σ ≤ A * Mm n := by
        rw [hσ, ← abs_mul, h1, hA, sum_mul]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hMmb n i0 t) (abs_nonneg _)
      have h4 : |(γ n i0 : ℝ)| ≤ A * Mm n / σ := (le_div_iff₀ hσ0).2 h3
      have h5 : |(γ n t : ℝ)| ≤ |(γ n i0 : ℝ)| + Mm n := by
        have h6 := hMmb n t i0
        have h7 := abs_sub_abs_le_abs_sub (γ n t : ℝ) (γ n i0)
        linarith
      have e : B * exp (-(R * Y n)) = A * Mm n / σ + Mm n := by
        simp only [hB, hMm]; ring
      linarith
    have hzero : ∀ t, γ n t = 0 := by
      intro t
      by_contra h0
      have h1 := lattice_low (hl t) hL (hY0 n) (hγlat n t) h0
      have h2 := h1.trans (hall t)
      have h3 : exp (-(R * Y n)) = exp (-Y n) * exp (-((R - 1) * Y n)) := by
        rw [← exp_add]; congr 1; ring
      rw [h3, div_le_iff₀ hLR] at h2
      have h4 : (1 : ℝ) ≤ B * exp (-((R - 1) * Y n)) * L := by
        have h5 : exp (-Y n) * 1 ≤ exp (-Y n) * (B * exp (-((R - 1) * Y n)) * L) := by
          rw [mul_one]
          refine h2.trans (le_of_eq ?_)
          ring
        exact le_of_mul_le_mul_left h5 (exp_pos _)
      have h6 : B * exp (-((R - 1) * Y n)) * L < 1 := by
        have h7 : exp (-((R - 1) * Y n)) * ((B + 1) * L) < 1 :=
          (lt_div_iff₀ (mul_pos (by linarith) hLR)).1 hnsmall
        have h8 : B * exp (-((R - 1) * Y n)) * L ≤ exp (-((R - 1) * Y n)) * ((B + 1) * L) := by
          have h9 : 0 ≤ exp (-((R - 1) * Y n)) * L := mul_nonneg (exp_pos _).le hLR.le
          nlinarith
        linarith
      linarith
    obtain ⟨a, b, hab⟩ := hγne n
    exact hab (by rw [hzero a, hzero b])
  obtain ⟨M, hMi, k, hk, f, hf, hbound⟩ :=
    flag l hl hs0 hST L hL Y hYt γ hγlat Γ Mm C2 hΓb hMmb hΓC hγne hrel
  set δ : ℝ := ((k : ℝ) - 1) * R - ((∑ t, lamB l f t) - lc) with hδ
  have hδ0 : 0 < δ := by
    have := habove k hk f hf
    rw [hlcAll] at this
    rw [hδ]; linarith
  have h1 := hbound (δ / 2) (half_pos hδ0)
  set K : ℝ := C2 * (2 * P) ^ (k - 1) with hK
  have htend : Tendsto (fun n => K * exp (-(δ / 2 * Y n))) atTop (nhds (K * 0)) :=
    (tendsto_exp_neg_atTop_nhds_zero.comp (hYt.const_mul_atTop (half_pos hδ0))).const_mul K
  rw [mul_zero] at htend
  have h2 : ∀ᶠ n in atTop, K * exp (-(δ / 2 * Y n)) < 1 := htend.eventually_lt_const one_pos
  obtain ⟨n, hnM, hn1, hn2⟩ :=
    (Nat.frequently_atTop_iff_infinite.2 hMi |>.and_eventually (h1.and h2)).exists
  have h3 := hn1 hnM
  have h4 : Γ n * Mm n ^ (k - 1) * exp ((∑ t, lamB l f t) * Y n)
      = K * exp (-(δ * Y n)) := by
    have hk1 : (((k - 1 : ℕ)) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have e : exp (-(δ * Y n)) = exp (-(lc * Y n)) * exp (-(R * Y n)) ^ (k - 1)
        * exp ((∑ t, lamB l f t) * Y n) := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add, hk1]
      congr 1
      rw [hδ]; ring
    simp only [hΓ, hMm, hK]
    rw [e, mul_pow]
    ring
  rw [h4] at h3
  have h5 : exp (-(δ / 2) * Y n) * 1 ≤ exp (-(δ / 2) * Y n) * (K * exp (-(δ / 2 * Y n))) := by
    rw [mul_one]
    refine h3.trans (le_of_eq ?_)
    have : exp (-(δ * Y n)) = exp (-(δ / 2) * Y n) * exp (-(δ / 2 * Y n)) := by
      rw [← exp_add]; congr 1; ring
    rw [this]; ring
  exact absurd (le_of_mul_le_mul_left h5 (exp_pos _)) (not_le.2 hn2)

/-! ## The statements on digits -/

lemma alpha_const {α : ℕ → ℚ} {n m : ℕ} (hnm : n ≤ m)
    (h : ∀ j, n < j → j ≤ m → α j - α (j - 1) = 0) : α n = α m := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have h1 := ih fun j hj hjm => h j hj (le_trans hjm (Nat.le_succ _))
    have h2 := h (m + 1) (Nat.lt_succ_of_le hm) le_rfl
    rw [Nat.add_sub_cancel, sub_eq_zero] at h2
    rw [h1, h2]

/-- The bound `l ^ (-⌊Z / log l⌋) ≤ l e^(-Z)`. -/
lemma pow_floor_bound {l : ℕ} (hl : 2 ≤ l) {Z : ℝ} (hZ : 0 ≤ Z) :
    1 / (l : ℝ) ^ ⌊Z / log l⌋₊ ≤ (l : ℝ) * exp (-Z) := by
  have hlog : 0 < log (l : ℝ) := log_pos (by exact_mod_cast (show 1 < l by omega))
  have hlR : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  set m := ⌊Z / log (l : ℝ)⌋₊ with hm
  have h1 : Z < ((m : ℝ) + 1) * log l :=
    (div_lt_iff₀ hlog).1 (Nat.lt_floor_add_one (Z / log (l : ℝ)))
  have h2 : exp Z ≤ (l : ℝ) ^ m * l := by
    rw [← pow_succ, ← exp_log (pow_pos hlR (m + 1)), log_pow, exp_le_exp]
    push_cast
    exact h1.le
  rw [div_le_iff₀ (pow_pos hlR _), exp_neg]
  rw [show (l : ℝ) * (exp Z)⁻¹ * (l : ℝ) ^ m = ((l : ℝ) ^ m * l) / exp Z by
    rw [div_eq_mul_inv]; ring]
  rwa [one_le_div (exp_pos _)]

/-- **Theorem 6.16 (a), digit changes.** -/
theorem window_changes (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (R : ℝ) (hR : 1 < R) (habove : Above l R)
    (P : ℝ) (hP : ∀ i, (l i : ℝ) ≤ P) :
    ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ ξ : ℝ,
      (∀ (i : Fin s) (k : ℕ), Y < (k : ℝ) * log (l i) → (k : ℝ) * log (l i) ≤ R * Y →
        digit (l i) ξ k = digit (l i) ξ (k + 1)) →
      ∃ z : ℤ, |ξ - (z : ℝ) / ((Lc l : ℝ) * gAll l Y)| ≤ P * exp (-(R * Y)) := by
  have hs0 : 0 < s := by omega
  have hP0 : 0 ≤ P := le_trans (Nat.cast_nonneg _) (hP ⟨0, hs0⟩)
  obtain ⟨Y0, hY0⟩ := all_equal l hl hs hST (Lc l) (Lc_ne_zero l hl) R hR habove P hP0
  refine ⟨max Y0 0, fun Y hY ξ hdig => ?_⟩
  have hY' : 0 ≤ Y := le_trans (le_max_right _ _) hY
  set α : Fin s → ℚ := fun i => alphaDC (l i) ξ ⌊Y / log (l i)⌋₊ with hα
  have hlat : ∀ i, InLat (Lc l * l i ^ ⌊Y / log (l i)⌋₊) (α i) := fun i =>
    inLat_approx l hl i (approxDC (hl i) ξ) _
  have hclose : ∀ i, |ξ - (α i : ℝ)| ≤ P * exp (-(R * Y)) := by
    intro i
    have hlog : 0 < log (l i) := log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
    have hRY : 0 ≤ R * Y := mul_nonneg (by linarith) hY'
    set n := ⌊Y / log (l i)⌋₊ with hn
    set m := ⌊R * Y / log (l i)⌋₊ with hm
    have hnm : n ≤ m := Nat.floor_le_floor
      (div_le_div_of_nonneg_right (le_mul_of_one_le_left hY' hR.le) hlog.le)
    have hconst : alphaDC (l i) ξ n = alphaDC (l i) ξ m := by
      refine alpha_const hnm fun j hj hjm => ?_
      have hj1 : 1 ≤ j := by omega
      have h1 : Y < (j : ℝ) * log (l i) := by
        have h2 : n + 1 ≤ j := hj
        have h3 : Y / log (l i) < (j : ℝ) :=
          lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast h2)
        exact (div_lt_iff₀ hlog).1 h3
      have h4 : (j : ℝ) * log (l i) ≤ R * Y := by
        have h5 : (j : ℝ) ≤ R * Y / log (l i) :=
          le_trans (by exact_mod_cast hjm) (Nat.floor_le (div_nonneg hRY hlog.le))
        exact (le_div_iff₀ hlog).1 h5
      rw [alphaDC_sub (hl i) ξ hj1, hdig i j h1 h4, sub_self, Int.cast_zero, zero_div]
    have h6 := (approxDC (hl i) ξ).close m
    rw [← hconst] at h6
    refine h6.trans ((pow_floor_bound (hl i) hRY).trans ?_)
    exact mul_le_mul_of_nonneg_right (hP i) (exp_pos _).le
  have heq := hY0 Y (le_trans (le_max_left _ _) hY) ξ α hlat hclose
  set i0 : Fin s := ⟨0, hs0⟩ with hi0
  have hcommon : InLat (Lc l * gAll l Y) (α i0) :=
    common_inLat hs0 (Lc l) Y fun i => by rw [heq i0 i]; exact hlat i
  obtain ⟨z, hz⟩ := hcommon
  refine ⟨z, ?_⟩
  have hden : ((Lc l : ℝ) * gAll l Y) ≠ 0 := by
    have hne : (univ : Finset (Fin s)).Nonempty := ⟨i0, mem_univ _⟩
    exact mul_ne_zero (by exact_mod_cast Lc_ne_zero l hl)
      (by exact_mod_cast (gcdA_pos hl univ hne Y).ne')
  have e : (z : ℝ) / ((Lc l : ℝ) * gAll l Y) = (α i0 : ℝ) := by
    rw [div_eq_iff hden]
    have := congrArg (fun q : ℚ => (q : ℝ)) hz
    push_cast at this
    exact this.symm
  rw [e]
  exact hclose i0

/-- **Theorem 6.16 (a), non-zero digits.** -/
theorem window_nonzero (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (R : ℝ) (hR : 1 < R) (habove : Above l R)
    (P : ℝ) (hP : ∀ i, (l i : ℝ) ≤ P) :
    ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ ξ : ℝ,
      (∀ (i : Fin s) (k : ℕ), Y < (k : ℝ) * log (l i) → (k : ℝ) * log (l i) ≤ R * Y →
        digit (l i) ξ k = 0) →
      ∃ z : ℤ, 0 ≤ ξ - (z : ℝ) / (gAll l Y : ℝ) ∧
        ξ - (z : ℝ) / (gAll l Y : ℝ) ≤ P * exp (-(R * Y)) := by
  have hs0 : 0 < s := by omega
  have hP0 : 0 ≤ P := le_trans (Nat.cast_nonneg _) (hP ⟨0, hs0⟩)
  obtain ⟨Y0, hY0⟩ := all_equal l hl hs hST 1 one_ne_zero R hR habove P hP0
  refine ⟨max Y0 0, fun Y hY ξ hdig => ?_⟩
  have hY' : 0 ≤ Y := le_trans (le_max_right _ _) hY
  set α : Fin s → ℚ := fun i => alphaNZ (l i) ξ ⌊Y / log (l i)⌋₊ with hα
  have hlat : ∀ i, InLat (1 * l i ^ ⌊Y / log (l i)⌋₊) (α i) := by
    intro i
    refine ⟨⌊ξ * (l i : ℝ) ^ ⌊Y / log (l i)⌋₊⌋, ?_⟩
    have h0 : ((l i : ℚ)) ^ ⌊Y / log (l i)⌋₊ ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (show l i ≠ 0 by have := hl i; omega))
    simp only [hα, alphaNZ, one_mul, Nat.cast_pow]
    rw [div_mul_cancel₀ _ h0]
  have hlow : ∀ (i : Fin s) (n : ℕ), (alphaNZ (l i) ξ n : ℝ) ≤ ξ := by
    intro i n
    have hlR : (0 : ℝ) < (l i : ℝ) ^ n :=
      pow_pos (by exact_mod_cast (show 0 < l i by have := hl i; omega)) _
    simp only [alphaNZ, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_natCast]
    rw [div_le_iff₀ hlR]
    exact Int.floor_le _
  have hclose : ∀ i, |ξ - (α i : ℝ)| ≤ P * exp (-(R * Y)) := by
    intro i
    have hlog : 0 < log (l i) := log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
    have hRY : 0 ≤ R * Y := mul_nonneg (by linarith) hY'
    set n := ⌊Y / log (l i)⌋₊ with hn
    set m := ⌊R * Y / log (l i)⌋₊ with hm
    have hnm : n ≤ m := Nat.floor_le_floor
      (div_le_div_of_nonneg_right (le_mul_of_one_le_left hY' hR.le) hlog.le)
    have hconst : alphaNZ (l i) ξ n = alphaNZ (l i) ξ m := by
      refine alpha_const hnm fun j hj hjm => ?_
      have hj1 : 1 ≤ j := by omega
      have h1 : Y < (j : ℝ) * log (l i) := by
        have h2 : n + 1 ≤ j := hj
        have h3 : Y / log (l i) < (j : ℝ) :=
          lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast h2)
        exact (div_lt_iff₀ hlog).1 h3
      have h4 : (j : ℝ) * log (l i) ≤ R * Y := by
        have h5 : (j : ℝ) ≤ R * Y / log (l i) :=
          le_trans (by exact_mod_cast hjm) (Nat.floor_le (div_nonneg hRY hlog.le))
        exact (le_div_iff₀ hlog).1 h5
      rw [alphaNZ_sub (hl i) ξ hj1, hdig i j h1 h4, Int.cast_zero, zero_div]
    have h6 := (approxNZ (hl i) ξ).close m
    rw [← hconst] at h6
    refine h6.trans ((pow_floor_bound (hl i) hRY).trans ?_)
    exact mul_le_mul_of_nonneg_right (hP i) (exp_pos _).le
  have heq := hY0 Y (le_trans (le_max_left _ _) hY) ξ α hlat hclose
  set i0 : Fin s := ⟨0, hs0⟩ with hi0
  have hcommon : InLat (1 * gAll l Y) (α i0) :=
    common_inLat hs0 1 Y fun i => by rw [heq i0 i]; exact hlat i
  obtain ⟨z, hz⟩ := hcommon
  refine ⟨z, ?_⟩
  have hden : (gAll l Y : ℝ) ≠ 0 := by
    have hne : (univ : Finset (Fin s)).Nonempty := ⟨i0, mem_univ _⟩
    exact_mod_cast (gcdA_pos hl univ hne Y).ne'
  have e : (z : ℝ) / (gAll l Y : ℝ) = (α i0 : ℝ) := by
    rw [div_eq_iff hden]
    have := congrArg (fun q : ℚ => (q : ℝ)) hz
    push_cast at this
    rw [one_mul] at this
    exact this.symm
  rw [e]
  have h1 := hlow i0 ⌊Y / log (l i0)⌋₊
  refine ⟨sub_nonneg.2 h1, ?_⟩
  exact (le_abs_self _).trans (hclose i0)

end TwoPrimesFlag
