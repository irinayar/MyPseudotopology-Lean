import LeanCheck.ThreePrimesMainM28

/-!
# ThreePrimesCountM43: how many witnesses

For chains `p i` and targets `b i` a witness at radius `r` is an integer `k` with
`Small (p i) r (k - b i)` for every `i`.

* `grid_card_le`: at most `2 r L + 1` points of a grid of spacing `1 / L` lie within `r` of `ℤ`.
* `card_good_le`: the number of residues modulo `p ^ n ^ 2` passing the first `n` levels.
* `count_upper_M43`: for pairwise coprime bases, `H` consecutive integers contain at most
  `C * H * (2 r) ^ (B * sqrt (log H))` witnesses, where `B = sqrt (∑ 1 / log (p i))`.
* `box_M43`: from one witness at radius `η`, many witnesses at radius `η + ε`.
* `count_lower_M43`: if witnesses exist at every radius then, for every
  `c > A * log (1 / r)` with `A = ∑ 1 / sqrt (log (p i))`, for all large `X` there are at least
  `X * exp (-c * sqrt (log X))` witnesses in `[1, X]`.
* `count_lower_three_M43`: the same for three chains from the hypotheses of `diagonal_density`.
-/

namespace ThreePrimesCountM43

open Finset Real Filter TwoPrimesEffective

/-! ## The upper bound -/

lemma grid_card_le (L : ℕ) (hL : 0 < L) (θ r : ℝ) (hr : 0 < r) :
    (((range L).filter (fun t : ℕ =>
        |((t : ℝ) + θ) / L - round (((t : ℝ) + θ) / L)| < r)).card : ℝ) ≤ 2 * r * L + 1 := by
  classical
  set F := (range L).filter (fun t : ℕ =>
    |((t : ℝ) + θ) / L - round (((t : ℝ) + θ) / L)| < r) with hF
  set lo : ℤ := ⌊-(r * L) - θ⌋ with hlo
  set w : ℤ := ⌊2 * r * L⌋ with hw
  set f : ℕ → ℤ := fun t => (t : ℤ) - (L : ℤ) * round (((t : ℝ) + θ) / L) with hf
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hw0 : 0 ≤ w := Int.floor_nonneg.mpr (by positivity)
  have hmaps : ∀ t ∈ F, f t ∈ Ioc lo (lo + w + 1) := by
    intro t ht
    have h := (mem_filter.mp ht).2
    have e : ((f t : ℤ) : ℝ) + θ
        = L * (((t : ℝ) + θ) / L - round (((t : ℝ) + θ) / L)) := by
      simp only [hf]
      push_cast
      field_simp
      ring
    have habs : |((f t : ℤ) : ℝ) + θ| < r * L := by
      rw [e, abs_mul, abs_of_pos hLr, mul_comm r]
      exact mul_lt_mul_of_pos_left h hLr
    have h12 := abs_lt.mp habs
    have h1 : (lo : ℝ) ≤ -(r * L) - θ := Int.floor_le _
    have h2 : -(r * L) - θ < lo + 1 := Int.lt_floor_add_one _
    have h3 : 2 * r * L < w + 1 := Int.lt_floor_add_one _
    rw [mem_Ioc]
    refine ⟨?_, ?_⟩
    · have : (lo : ℝ) < (f t : ℝ) := by linarith [h12.1]
      exact_mod_cast this
    · have : (f t : ℝ) < ((lo + w + 2 : ℤ) : ℝ) := by
        push_cast
        linarith [h12.2]
      have : f t < lo + w + 2 := by exact_mod_cast this
      omega
  have hinj : Set.InjOn f F := by
    intro a ha b hb hab
    have ha' := mem_range.mp (mem_filter.mp ha).1
    have hb' := mem_range.mp (mem_filter.mp hb).1
    have hd : (L : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
      refine ⟨round (((a : ℝ) + θ) / L) - round (((b : ℝ) + θ) / L), ?_⟩
      simp only [hf] at hab
      linear_combination hab
    have hlt : |(a : ℤ) - (b : ℤ)| < (L : ℤ) := by
      rw [abs_lt]
      omega
    have := Int.eq_zero_of_abs_lt_dvd hd hlt
    omega
  have hcard := card_le_card_of_injOn f hmaps hinj
  rw [Int.card_Ioc] at hcard
  have e2 : lo + w + 1 - lo = w + 1 := by ring
  rw [e2] at hcard
  have h4 : ((F.card : ℕ) : ℤ) ≤ w + 1 := by omega
  have h5 : (F.card : ℝ) ≤ (w : ℝ) + 1 := by exact_mod_cast h4
  exact le_trans h5 (by linarith [Int.floor_le (2 * r * L)])

/-- The residues modulo `p ^ n ^ 2` passing the levels up to `n`. -/
noncomputable def good (p : ℕ) (r : ℝ) (n : ℕ) : Finset ℕ := by
  classical
  exact (range (p ^ (n ^ 2))).filter (fun x : ℕ => ∀ j ≤ n,
    |(x : ℝ) / (p : ℝ) ^ (j ^ 2) - round ((x : ℝ) / (p : ℝ) ^ (j ^ 2))| < r)

lemma mem_good {p : ℕ} {r : ℝ} {n x : ℕ} :
    x ∈ good p r n ↔ x < p ^ (n ^ 2) ∧ ∀ j ≤ n,
      |(x : ℝ) / (p : ℝ) ^ (j ^ 2) - round ((x : ℝ) / (p : ℝ) ^ (j ^ 2))| < r := by
  classical
  simp only [good, mem_filter, mem_range]

/-- Adding a multiple of the modulus does not change the distance to `ℤ`. -/
lemma dist_shift {p j : ℕ} (hp : 0 < p) {x y : ℤ} (h : (p : ℤ) ^ (j ^ 2) ∣ x - y) :
    |(x : ℝ) / (p : ℝ) ^ (j ^ 2) - round ((x : ℝ) / (p : ℝ) ^ (j ^ 2))|
      = |(y : ℝ) / (p : ℝ) ^ (j ^ 2) - round ((y : ℝ) / (p : ℝ) ^ (j ^ 2))| := by
  obtain ⟨c, hc⟩ := h
  have hP : (p : ℝ) ^ (j ^ 2) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
  have hx : (x : ℝ) = y + (p : ℝ) ^ (j ^ 2) * c := by
    have : x = y + (p : ℤ) ^ (j ^ 2) * c := by omega
    exact_mod_cast this
  have e : (x : ℝ) / (p : ℝ) ^ (j ^ 2) = (y : ℝ) / (p : ℝ) ^ (j ^ 2) + (c : ℝ) := by
    rw [hx]; field_simp
  rw [e, round_add_intCast]
  push_cast
  congr 1
  ring

lemma good_step (p : ℕ) (hp : 2 ≤ p) (r : ℝ) (hr : 0 < r) (n : ℕ) :
    ((good p r (n + 1)).card : ℝ)
      ≤ (2 * r * (p : ℝ) ^ (2 * n + 1) + 1) * (good p r n).card := by
  classical
  have hp0 : 0 < p := by omega
  set Q : ℕ := p ^ (n ^ 2) with hQ
  set L : ℕ := p ^ (2 * n + 1) with hL
  have hQ0 : 0 < Q := pow_pos hp0 _
  have hL0 : 0 < L := pow_pos hp0 _
  have hQL : p ^ ((n + 1) ^ 2) = Q * L := by
    rw [hQ, hL, ← pow_add]; congr 1; ring
  have himage : (good p r (n + 1)).image (fun x => x % Q) ⊆ good p r n := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    rw [mem_good] at hx ⊢
    refine ⟨Nat.mod_lt _ hQ0, fun j hj => ?_⟩
    have hdvd : (p : ℤ) ^ (j ^ 2) ∣ ((x % Q : ℕ) : ℤ) - (x : ℤ) := by
      have h1 : (p : ℤ) ^ (j ^ 2) ∣ (Q : ℤ) := by
        rw [hQ]; push_cast
        exact pow_dvd_pow _ (Nat.pow_le_pow_left hj 2)
      have h2 : ((x % Q : ℕ) : ℤ) - (x : ℤ) = -((Q : ℤ) * ((x / Q : ℕ) : ℤ)) := by
        have h3 := Nat.mod_add_div x Q
        have h4 : ((x % Q : ℕ) : ℤ) + (Q : ℤ) * ((x / Q : ℕ) : ℤ) = (x : ℤ) := by
          exact_mod_cast h3
        omega
      rw [h2]
      exact (h1.mul_right _).neg_right
    have h := dist_shift (p := p) (j := j) hp0 hdvd
    simp only [Int.cast_natCast] at h
    rw [h]
    exact hx.2 j (by omega)
  have hfib : ∀ c ∈ (good p r (n + 1)).image (fun x => x % Q),
      ((good p r (n + 1)).filter (fun x => x % Q = c)).card ≤ ⌊2 * r * (L : ℝ) + 1⌋₊ := by
    intro c _
    apply Nat.le_floor
    have hg := grid_card_le L hL0 ((c : ℝ) / Q) r hr
    refine le_trans ?_ hg
    refine Nat.cast_le.mpr (card_le_card_of_injOn (fun x => x / Q) ?_ ?_)
    · intro x hx
      obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
      rw [mem_good] at hx1
      show x / Q ∈ (range L).filter (fun t : ℕ =>
        |((t : ℝ) + (c : ℝ) / Q) / L - round (((t : ℝ) + (c : ℝ) / Q) / L)| < r)
      rw [mem_filter, mem_range]
      refine ⟨?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hQ0]
        have := hx1.1
        rw [hQL, Nat.mul_comm] at this
        exact this
      · have h := hx1.2 (n + 1) le_rfl
        have e : (x : ℝ) / (p : ℝ) ^ ((n + 1) ^ 2)
            = (((x / Q : ℕ) : ℝ) + (c : ℝ) / Q) / L := by
          have h1 : ((p : ℝ) ^ ((n + 1) ^ 2)) = (Q : ℝ) * L := by exact_mod_cast hQL
          have h2 : (x : ℝ) = (c : ℝ) + (Q : ℝ) * ((x / Q : ℕ) : ℝ) := by
            have h3 := Nat.mod_add_div x Q
            rw [hx2] at h3
            exact_mod_cast h3.symm
          have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ0.ne'
          have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL0.ne'
          rw [h1]
          conv_lhs => rw [h2]
          field_simp
          ring
        rwa [e] at h
    · intro x hx y hy hxy
      have h1 := (mem_filter.mp hx).2
      have h2 := (mem_filter.mp hy).2
      have h3 := Nat.mod_add_div x Q
      have h4 := Nat.mod_add_div y Q
      simp only at hxy
      rw [h1, hxy] at h3
      rw [h2] at h4
      omega
  have hmain := card_le_mul_card_image (good p r (n + 1)) _ hfib
  have h1 : ((good p r (n + 1)).card : ℝ)
      ≤ (⌊2 * r * (L : ℝ) + 1⌋₊ : ℝ) * ((good p r (n + 1)).image (fun x => x % Q)).card := by
    exact_mod_cast hmain
  have h2 : (⌊2 * r * (L : ℝ) + 1⌋₊ : ℝ) ≤ 2 * r * (L : ℝ) + 1 := Nat.floor_le (by positivity)
  have h3 : (((good p r (n + 1)).image (fun x => x % Q)).card : ℝ) ≤ (good p r n).card := by
    exact_mod_cast card_le_card himage
  have e : ((L : ℕ) : ℝ) = (p : ℝ) ^ (2 * n + 1) := by rw [hL]; push_cast; rfl
  rw [← e]
  exact le_trans h1 (mul_le_mul h2 h3 (Nat.cast_nonneg _) (by positivity))

lemma sum_half_pow (n : ℕ) :
    ∑ j ∈ range n, ((1 : ℝ) / 2) ^ (2 * j + 1) = 2 / 3 * (1 - (1 / 4) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have e : ((1 : ℝ) / 2) ^ (2 * n + 1) = 1 / 2 * (1 / 4) ^ n := by
      rw [pow_succ, pow_mul]; norm_num; ring
    rw [e, pow_succ]; ring

lemma card_good_aux (p : ℕ) (hp : 2 ≤ p) (r : ℝ) (hr : 0 < r) (n : ℕ) :
    ((good p r n).card : ℝ) ≤ (2 * r) ^ n * (p : ℝ) ^ (n ^ 2)
      * Real.exp (1 / (2 * r) * ∑ j ∈ range n, ((1 : ℝ) / 2) ^ (2 * j + 1)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  induction n with
  | zero =>
    have : (good p r 0).card ≤ 1 := by
      refine le_trans (card_le_card (t := range 1) ?_) (by simp)
      intro x hx
      rw [mem_good] at hx
      rw [mem_range]
      simpa using hx.1
    simpa using (show ((good p r 0).card : ℝ) ≤ 1 by exact_mod_cast this)
  | succ n ih =>
    have hs := good_step p hp r hr n
    set L : ℝ := (p : ℝ) ^ (2 * n + 1) with hL
    have hL0 : 0 < L := pow_pos hp0 _
    have h2L : (2 : ℝ) ^ (2 * n + 1) ≤ L :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp) _
    have hfac : 2 * r * L + 1
        ≤ 2 * r * L * Real.exp (1 / (2 * r) * (1 / 2) ^ (2 * n + 1)) := by
      have hx : 1 / (2 * r * L) ≤ 1 / (2 * r) * (1 / 2) ^ (2 * n + 1) := by
        rw [div_pow, one_pow, div_mul_div_comm, one_mul]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left h2L (by positivity))
      have h1 := Real.add_one_le_exp (1 / (2 * r) * (1 / 2) ^ (2 * n + 1))
      have h2 : 2 * r * L + 1 = 2 * r * L * (1 + 1 / (2 * r * L)) := by field_simp
      rw [h2]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine le_trans hs (le_trans (mul_le_mul hfac ih (Nat.cast_nonneg _) (by positivity)) ?_)
    have e1 : (p : ℝ) ^ ((n + 1) ^ 2) = L * (p : ℝ) ^ (n ^ 2) := by
      rw [hL, ← pow_add]; congr 1; ring
    rw [sum_range_succ, mul_add (1 / (2 * r)), Real.exp_add, e1, pow_succ]
    exact le_of_eq (by ring)

lemma card_good_le (p : ℕ) (hp : 2 ≤ p) (r : ℝ) (hr : 0 < r) (n : ℕ) :
    ((good p r n).card : ℝ) ≤ Real.exp (1 / (2 * r)) * (2 * r) ^ n * (p : ℝ) ^ (n ^ 2) := by
  have h := card_good_aux p hp r hr n
  have hsum : ∑ j ∈ range n, ((1 : ℝ) / 2) ^ (2 * j + 1) ≤ 1 := by
    rw [sum_half_pow]
    have : (0 : ℝ) ≤ (1 / 4) ^ n := by positivity
    linarith
  have hexp : Real.exp (1 / (2 * r) * ∑ j ∈ range n, ((1 : ℝ) / 2) ^ (2 * j + 1))
      ≤ Real.exp (1 / (2 * r)) := by
    apply Real.exp_le_exp.mpr
    calc 1 / (2 * r) * ∑ j ∈ range n, ((1 : ℝ) / 2) ^ (2 * j + 1)
        ≤ 1 / (2 * r) * 1 := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 / (2 * r) := mul_one _
  refine le_trans h (le_trans (mul_le_mul_of_nonneg_left hexp (by positivity)) (le_of_eq ?_))
  ring

set_option maxHeartbeats 1000000 in
/-- **Upper bound.** -/
theorem count_upper_M43 {s : ℕ} (hs : 0 < s) (p : Fin s → ℕ) (hp : ∀ i, 2 ≤ p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (b : Fin s → ℤ)
    (r : ℝ) (hr : 0 < r) (hr2 : r < 1 / 2)
    (H : ℕ) (hH : 1 ≤ H) (a : ℤ) (W : Finset ℤ)
    (hW : ∀ k ∈ W, a ≤ k ∧ k < a + H ∧ ∀ i, Small (p i) r (k - b i)) :
    (W.card : ℝ) ≤ 2 * Real.exp (1 / (2 * r)) ^ s * (2 * r) ^ (-(s : ℝ)) * H
      * (2 * r) ^ (Real.sqrt (∑ i, 1 / Real.log (p i)) * Real.sqrt (Real.log H)) := by
  classical
  set S : ℝ := ∑ i, 1 / Real.log (p i) with hS
  set B : ℝ := Real.sqrt S with hB
  set h : ℝ := Real.sqrt (Real.log H) with hh
  have hlp : ∀ i, 0 < Real.log (p i) := fun i =>
    Real.log_pos (by exact_mod_cast (show 1 < p i by have := hp i; omega))
  have hS0 : 0 < S := by
    haveI : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
    exact sum_pos (fun i _ => one_div_pos.mpr (hlp i)) univ_nonempty
  have hB0 : 0 < B := Real.sqrt_pos.mpr hS0
  have hBB : B ^ 2 = S := Real.sq_sqrt hS0.le
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hlogH : 0 ≤ Real.log H := Real.log_nonneg hHr
  have hh2 : h ^ 2 = Real.log H := Real.sq_sqrt hlogH
  have hh0 : 0 ≤ h := Real.sqrt_nonneg _
  set n : Fin s → ℕ := fun i => ⌊h / (B * Real.log (p i))⌋₊ with hn
  set Q : Fin s → ℕ := fun i => p i ^ (n i ^ 2) with hQ
  set M : ℕ := ∏ i, Q i with hM
  have hQ0 : ∀ i, 0 < Q i := fun i => pow_pos (by have := hp i; omega) _
  have hM0 : 0 < M := prod_pos (fun i _ => hQ0 i)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  -- the product of the moduli is at most `H`
  have hMH : (M : ℝ) ≤ H := by
    have h1 : Real.log M = ∑ i, ((n i : ℝ) ^ 2) * Real.log (p i) := by
      rw [hM]
      push_cast
      rw [Real.log_prod (fun i _ => by
        have : (0 : ℝ) < Q i := by exact_mod_cast hQ0 i
        exact this.ne')]
      refine sum_congr rfl (fun i _ => ?_)
      simp only [hQ]
      push_cast
      rw [Real.log_pow]
      push_cast
      ring
    have h2 : ∀ i, ((n i : ℝ) ^ 2) * Real.log (p i) ≤ h ^ 2 / B ^ 2 * (1 / Real.log (p i)) := by
      intro i
      have h3 : (n i : ℝ) ≤ h / (B * Real.log (p i)) :=
        Nat.floor_le (div_nonneg hh0 (mul_pos hB0 (hlp i)).le)
      have h4 : (n i : ℝ) ^ 2 ≤ (h / (B * Real.log (p i))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
      refine le_trans (mul_le_mul_of_nonneg_right h4 (hlp i).le) (le_of_eq ?_)
      have := (hlp i).ne'
      have := hB0.ne'
      field_simp
    have h5 : Real.log M ≤ Real.log H := by
      rw [h1]
      refine le_trans (sum_le_sum (fun i _ => h2 i)) (le_of_eq ?_)
      rw [← mul_sum, ← hS, hBB, hh2, div_mul_cancel₀ _ hS0.ne']
    exact (Real.log_le_log_iff hMr (by linarith)).mp h5
  -- the sum of the depths
  have hsum : B * h - s ≤ ∑ i, (n i : ℝ) := by
    have h1 : ∀ i, h / (B * Real.log (p i)) - 1 ≤ (n i : ℝ) := by
      intro i
      have := Nat.lt_floor_add_one (h / (B * Real.log (p i)))
      simp only [hn]
      linarith
    refine le_trans (le_of_eq ?_) (sum_le_sum (fun i _ => h1 i))
    rw [sum_sub_distrib]
    have e : ∑ i, h / (B * Real.log (p i)) = B * h := by
      have e1 : ∀ i, h / (B * Real.log (p i)) = h / B * (1 / Real.log (p i)) := by
        intro i
        have := (hlp i).ne'
        have := hB0.ne'
        field_simp
      rw [sum_congr rfl (fun i _ => e1 i), ← mul_sum, ← hS, ← hBB]
      have := hB0.ne'
      field_simp
    rw [e]
    simp
  -- counting by residues
  have hres : ∀ k : ℤ, ∀ i, (((k - b i) % (Q i : ℤ)).toNat : ℤ) = (k - b i) % (Q i : ℤ) := by
    intro k i
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (hQ0 i).ne'))
  set g : ℤ → (Fin s → ℕ) := fun k i => ((k - b i) % (Q i : ℤ)).toNat with hg
  have himage : W.image g ⊆ Fintype.piFinset (fun i => good (p i) r (n i)) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    rw [Fintype.mem_piFinset]
    intro i
    have hp0 : 0 < p i := by have := hp i; omega
    have hQi : (0 : ℤ) < (Q i : ℤ) := by exact_mod_cast hQ0 i
    rw [mem_good]
    refine ⟨?_, fun j hj => ?_⟩
    · have h1 := Int.emod_lt_of_pos (k - b i) hQi
      have h2 := hres k i
      have h3 : ((g k i : ℕ) : ℤ) < (Q i : ℤ) := by simp only [hg]; omega
      simp only [hQ] at h3
      exact_mod_cast h3
    · have hdvd : (p i : ℤ) ^ (j ^ 2) ∣ ((g k i : ℕ) : ℤ) - (k - b i) := by
        have h1 : (p i : ℤ) ^ (j ^ 2) ∣ (Q i : ℤ) := by
          simp only [hQ]; push_cast
          exact pow_dvd_pow _ (Nat.pow_le_pow_left hj 2)
        have h2 : ((g k i : ℕ) : ℤ) - (k - b i) = -((Q i : ℤ) * ((k - b i) / (Q i : ℤ))) := by
          have h3 := Int.emod_add_mul_ediv (k - b i) (Q i : ℤ)
          have h4 := hres k i
          simp only [hg]
          omega
        rw [h2]
        exact (h1.mul_right _).neg_right
      have h5 := dist_shift (p := p i) (j := j) hp0 hdvd
      have h6 := (hW k hk).2.2 i j
      rw [← h5] at h6
      simpa using h6
  have hfib : ∀ x ∈ W.image g, (W.filter (fun k => g k = x)).card ≤ H / M + 1 := by
    intro x _
    have hcong : ∀ k ∈ W.filter (fun k => g k = x), ∀ k' ∈ W.filter (fun k => g k = x),
        (M : ℤ) ∣ k - k' := by
      intro k hk k' hk'
      have e1 := (mem_filter.mp hk).2
      have e2 := (mem_filter.mp hk').2
      have e3 : ∀ i, (Q i : ℤ) ∣ k - k' := by
        intro i
        have h1 : (k - b i) % (Q i : ℤ) = (k' - b i) % (Q i : ℤ) := by
          have h2 := congrFun (e1.trans e2.symm) i
          rw [← hres k i, ← hres k' i]
          simp only [hg] at h2
          rw [h2]
        have h3 : (Q i : ℤ) ∣ (k - b i) - (k' - b i) :=
          Int.ModEq.dvd (show (k' - b i) ≡ (k - b i) [ZMOD (Q i : ℤ)] from h1.symm)
        have e4 : (k - b i) - (k' - b i) = k - k' := by ring
        rwa [e4] at h3
      have : (∏ i, (Q i : ℤ)) ∣ k - k' := by
        refine Fintype.prod_dvd_of_coprime ?_ e3
        intro i j hij
        have : Nat.Coprime (Q i) (Q j) := (hco i j hij).pow _ _
        exact Nat.isCoprime_iff_coprime.mpr this
      simpa [hM] using this
    have hMz : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM0
    have hmap : ∀ k ∈ W.filter (fun k => g k = x),
        (k - a) / (M : ℤ) ∈ Icc (0 : ℤ) ((H / M : ℕ) : ℤ) := by
      intro k hk
      have h1 := hW k (mem_filter.mp hk).1
      rw [mem_Icc]
      refine ⟨Int.ediv_nonneg (by omega) hMz.le, ?_⟩
      push_cast
      exact Int.ediv_le_ediv hMz (by omega)
    have hinj : Set.InjOn (fun k => (k - a) / (M : ℤ)) (W.filter (fun k => g k = x)) := by
      intro k hk k' hk' he
      have h1 := hcong k hk k' hk'
      have h2 : (k - a) % (M : ℤ) = (k' - a) % (M : ℤ) := by
        refine (Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_))
        have e : (k - a) - (k' - a) = k - k' := by ring
        rwa [e]
      have h3 := Int.emod_add_mul_ediv (k - a) (M : ℤ)
      have h4 := Int.emod_add_mul_ediv (k' - a) (M : ℤ)
      simp only at he
      rw [h2, he] at h3
      omega
    have := card_le_card_of_injOn _ hmap hinj
    rw [Int.card_Icc] at this
    refine le_trans this (le_of_eq ?_)
    rw [sub_zero, ← Nat.cast_one, ← Nat.cast_add, Int.toNat_natCast]
  have hcount := card_le_mul_card_image W _ hfib
  have hpi : (W.image g).card ≤ ∏ i, (good (p i) r (n i)).card := by
    refine le_trans (card_le_card himage) (le_of_eq ?_)
    exact Fintype.card_piFinset _
  have h1 : (W.card : ℝ) ≤ ((H / M + 1 : ℕ) : ℝ) * ∏ i, ((good (p i) r (n i)).card : ℝ) := by
    have := le_trans hcount (Nat.mul_le_mul_left _ hpi)
    exact_mod_cast this
  have h2 : ((H / M + 1 : ℕ) : ℝ) ≤ 2 * H / M := by
    have h3 : (((H / M : ℕ)) : ℝ) ≤ (H : ℝ) / M := Nat.cast_div_le
    have h4 : (1 : ℝ) ≤ (H : ℝ) / M := (one_le_div hMr).mpr hMH
    have e : 2 * (H : ℝ) / M = (H : ℝ) / M + (H : ℝ) / M := by ring
    rw [e, Nat.cast_add, Nat.cast_one]
    linarith
  have h5 : ∏ i, ((good (p i) r (n i)).card : ℝ)
      ≤ Real.exp (1 / (2 * r)) ^ s * (2 * r) ^ (∑ i, n i) * M := by
    have h6 : ∀ i, ((good (p i) r (n i)).card : ℝ)
        ≤ Real.exp (1 / (2 * r)) * (2 * r) ^ (n i) * (Q i : ℝ) := by
      intro i
      have := card_good_le (p i) (hp i) r hr (n i)
      simpa [hQ] using this
    refine le_trans (Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => h6 i))
      (le_of_eq ?_)
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, card_univ,
      Fintype.card_fin, hM]
    push_cast
    ring
  have h2r : (0 : ℝ) < 2 * r := by linarith
  have h7 : (2 * r) ^ (∑ i, n i) ≤ (2 * r) ^ (-(s : ℝ)) * (2 * r) ^ (B * h) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h2r]
    refine Real.rpow_le_rpow_of_exponent_ge h2r (by linarith) ?_
    push_cast
    linarith
  have hE : (0 : ℝ) ≤ Real.exp (1 / (2 * r)) ^ s := by positivity
  calc (W.card : ℝ)
      ≤ (2 * H / M) * (Real.exp (1 / (2 * r)) ^ s * (2 * r) ^ (∑ i, n i) * M) :=
        le_trans h1 (mul_le_mul h2 h5 (prod_nonneg (fun i _ => Nat.cast_nonneg _))
          (by positivity))
    _ = 2 * Real.exp (1 / (2 * r)) ^ s * H * (2 * r) ^ (∑ i, n i) := by
        field_simp
    _ ≤ 2 * Real.exp (1 / (2 * r)) ^ s * H
          * ((2 * r) ^ (-(s : ℝ)) * (2 * r) ^ (B * h)) :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = _ := by ring

/-! ## The lower bound -/

lemma shifts_card (T : ℕ) (hT : 0 < T) (x ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ⌊ε * T⌋₊ ≤ ((univ : Finset (Fin T)).filter
      (fun j : Fin T => Int.fract (x - (j : ℝ) / T) < ε)).card := by
  classical
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hTz : (0 : ℤ) < T := by exact_mod_cast hT
  set m : ℤ := ⌊Int.fract x * T⌋ with hm
  have hFT : ⌊ε * T⌋₊ ≤ T := by
    refine Nat.floor_le_of_le ?_
    calc ε * T ≤ 1 * T := mul_le_mul_of_nonneg_right hε1 hTr.le
      _ = T := one_mul _
  have hlt : ∀ i : ℕ, ((m - i) % (T : ℤ)).toNat < T := by
    intro i
    have h1 := Int.emod_lt_of_pos (m - i) hTz
    have h2 := Int.emod_nonneg (m - i) hTz.ne'
    omega
  set f : ℕ → Fin T := fun i => ⟨((m - i) % (T : ℤ)).toNat, hlt i⟩ with hf
  have hmaps : ∀ i ∈ range ⌊ε * T⌋₊, f i ∈ (univ : Finset (Fin T)).filter
      (fun j : Fin T => Int.fract (x - (j : ℝ) / T) < ε) := by
    intro i hi
    rw [mem_range] at hi
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have hiT : ((i : ℝ) + 1) ≤ ε * T := by
      have h1 : ((i + 1 : ℕ) : ℝ) ≤ (⌊ε * T⌋₊ : ℝ) := by exact_mod_cast hi
      have h2 := Nat.floor_le (show 0 ≤ ε * T by positivity)
      push_cast at h1
      linarith
    set d : ℝ := Int.fract x * T - m with hd
    have hd0 : 0 ≤ d := by
      have := Int.floor_le (Int.fract x * T); rw [hd]; linarith
    have hd1 : d < 1 := by
      have := Int.lt_floor_add_one (Int.fract x * T); rw [hd]; linarith
    set v : ℝ := (d + i) / T with hv
    have hvε : v < ε := by
      rw [hv, div_lt_iff₀ hTr]; linarith
    have hv0 : 0 ≤ v := div_nonneg (by positivity) hTr.le
    have hval : (((f i : Fin T) : ℕ) : ℝ) = (m : ℝ) - i - T * (((m - i) / (T : ℤ) : ℤ) : ℝ) := by
      have h1 : (((f i : Fin T) : ℕ) : ℤ) = (m - i) % (T : ℤ) := by
        simp only [hf]
        exact Int.toNat_of_nonneg (Int.emod_nonneg _ hTz.ne')
      have h2 := Int.emod_add_mul_ediv (m - i) (T : ℤ)
      have h3 : (((f i : Fin T) : ℕ) : ℤ) = m - i - T * ((m - i) / (T : ℤ)) := by omega
      exact_mod_cast h3
    have e5 : x = (⌊x⌋ : ℝ) + (d + (m : ℝ)) / T := by
      have e4 : (d + (m : ℝ)) / T = Int.fract x := by
        rw [div_eq_iff hTr.ne', hd]; ring
      rw [e4]
      exact (Int.floor_add_fract x).symm
    have hx : x - (((f i : Fin T) : ℕ) : ℝ) / T
        = v + ((⌊x⌋ + (m - i) / (T : ℤ) : ℤ) : ℝ) := by
      rw [hval, hv]
      generalize (m - (i : ℤ)) / (T : ℤ) = k1
      push_cast
      have hTne : (T : ℝ) ≠ 0 := hTr.ne'
      calc x - ((m : ℝ) - i - T * k1) / T
          = ((⌊x⌋ : ℝ) + (d + (m : ℝ)) / T) - ((m : ℝ) - i - T * k1) / T := by rw [← e5]
        _ = (d + i) / T + ((⌊x⌋ : ℝ) + k1) := by field_simp; ring
    rw [hx, Int.fract_add_intCast,
      Int.fract_eq_self.mpr ⟨hv0, lt_of_lt_of_le hvε hε1⟩]
    exact hvε
  have hinj : Set.InjOn f (range ⌊ε * T⌋₊) := by
    intro i hi j hj hij
    rw [coe_range, Set.mem_Iio] at hi hj
    have h1 : ((m - i) % (T : ℤ)).toNat = ((m - j) % (T : ℤ)).toNat := Fin.ext_iff.mp hij
    have h2 : (m - i) % (T : ℤ) = (m - j) % (T : ℤ) := by
      have := Int.emod_nonneg (m - i) hTz.ne'
      have := Int.emod_nonneg (m - j) hTz.ne'
      omega
    have h3 : (T : ℤ) ∣ (m - j) - (m - i) := Int.ModEq.dvd h2
    have h4 : |(m - j) - (m - i)| < (T : ℤ) := by
      rw [abs_lt]
      omega
    have := Int.eq_zero_of_abs_lt_dvd h3 h4
    omega
  have := card_le_card_of_injOn f hmaps hinj
  rwa [card_range] at this

set_option maxHeartbeats 1000000 in
/-- **From one witness to many.** -/
theorem box_M43 {s : ℕ} (p : Fin s → ℕ) (hp : ∀ i, 2 ≤ p i) (b : Fin s → ℤ) (k0 : ℤ)
    (η ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (h0 : ∀ i, Small (p i) η (k0 - b i))
    (Y T : ℕ) (hT : 0 < T) (J : Fin s → ℕ)
    (hJ : ∀ i n, J i < n → (Y : ℝ) < ε * (p i : ℝ) ^ (n ^ 2)) :
    ∃ W : Finset ℤ, (∀ k ∈ W, k0 < k ∧ k ≤ k0 + Y ∧ ∀ i, Small (p i) (η + ε) (k - b i)) ∧
      ((Y : ℝ) + 1) * ((⌊ε * T⌋₊ : ℝ) / T) ^ (∑ i, J i) - 1 ≤ W.card := by
  classical
  set C := (i : Fin s) × Fin (J i) with hC
  have hCcard : Fintype.card C = ∑ i, J i := by
    simp [hC]
  set Q : C → ℕ := fun c => p c.1 ^ (((c.2 : ℕ) + 1) ^ 2) with hQ
  set x : ℕ → C → ℝ := fun n c => (n : ℝ) / (Q c : ℝ) with hx
  set G : (C → Fin T) → ℕ → Prop := fun θ n =>
    ∀ c, Int.fract (x n c - ((θ c : ℕ) : ℝ) / T) < ε with hG
  set S : (C → Fin T) → Finset ℕ := fun θ => (range (Y + 1)).filter (G θ) with hSdef
  set F : ℕ := ⌊ε * T⌋₊ with hF
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hcol : ∀ n, F ^ (∑ i, J i) ≤ ((univ : Finset (C → Fin T)).filter (fun θ => G θ n)).card := by
    intro n
    have e : (univ : Finset (C → Fin T)).filter (fun θ => G θ n)
        = Fintype.piFinset (fun c => (univ : Finset (Fin T)).filter
            (fun j : Fin T => Int.fract (x n c - ((j : ℕ) : ℝ) / T) < ε)) := by
      ext θ
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, hG]
    rw [e, Fintype.card_piFinset, ← hCcard, ← card_univ (α := C), ← prod_const]
    exact Finset.prod_le_prod' (fun c _ => shifts_card T hT (x n c) ε hε.le hε1)
  have hdouble : ∑ θ : C → Fin T, (S θ).card
      = ∑ n ∈ range (Y + 1), ((univ : Finset (C → Fin T)).filter (fun θ => G θ n)).card := by
    simp only [hSdef, card_filter]
    exact sum_comm
  have hlow : (Y + 1) * F ^ (∑ i, J i) ≤ ∑ θ : C → Fin T, (S θ).card := by
    rw [hdouble]
    calc (Y + 1) * F ^ (∑ i, J i) = ∑ _n ∈ range (Y + 1), F ^ (∑ i, J i) := by
          rw [sum_const, card_range, smul_eq_mul]
      _ ≤ _ := sum_le_sum (fun n _ => hcol n)
  have hex : ∃ θ : C → Fin T,
      ((Y : ℝ) + 1) * ((F : ℝ) / T) ^ (∑ i, J i) ≤ (S θ).card := by
    haveI : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
    have hsum : ∑ _θ : C → Fin T, ((Y : ℝ) + 1) * ((F : ℝ) / T) ^ (∑ i, J i)
        ≤ ∑ θ : C → Fin T, ((S θ).card : ℝ) := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, hCcard, nsmul_eq_mul]
      have e : ((T ^ (∑ i, J i) : ℕ) : ℝ) * (((Y : ℝ) + 1) * ((F : ℝ) / T) ^ (∑ i, J i))
          = (((Y + 1) * F ^ (∑ i, J i) : ℕ) : ℝ) := by
        push_cast
        rw [div_pow]
        have : (T : ℝ) ^ (∑ i, J i) ≠ 0 := pow_ne_zero _ hTr.ne'
        field_simp
      rw [e]
      exact_mod_cast hlow
    obtain ⟨θ, _, hθ⟩ := exists_le_of_sum_le univ_nonempty hsum
    exact ⟨θ, hθ⟩
  obtain ⟨θ, hθ⟩ := hex
  rcases (S θ).eq_empty_or_nonempty with hS | hS
  · refine ⟨∅, by simp, ?_⟩
    rw [hS] at hθ
    simp only [card_empty, Nat.cast_zero] at hθ ⊢
    linarith
  set n0 := (S θ).min' hS with hn0
  have hn0S : n0 ∈ S θ := min'_mem _ _
  set W : Finset ℤ := ((S θ).erase n0).image (fun n : ℕ => k0 + ((n : ℤ) - n0)) with hWdef
  have hWcard : W.card = (S θ).card - 1 := by
    rw [hWdef, card_image_of_injective _ (fun a b h => by simpa using h),
      card_erase_of_mem hn0S]
  refine ⟨W, ?_, ?_⟩
  swap
  · have h1 : 1 ≤ (S θ).card := card_pos.mpr hS
    rw [hWcard, Nat.cast_sub h1, Nat.cast_one]
    linarith
  intro k hk
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
  obtain ⟨hne, hnS⟩ := mem_erase.mp hn
  have hlt : n0 < n := lt_of_le_of_ne (min'_le _ _ hnS) (Ne.symm hne)
  have hnY : n < Y + 1 := mem_range.mp (mem_filter.mp hnS).1
  have hn0Y : n0 < Y + 1 := mem_range.mp (mem_filter.mp hn0S).1
  refine ⟨by omega, by omega, fun i => ?_⟩
  have hsmall : Small (p i) ε ((n : ℤ) - n0) := by
    intro l
    have hp0 : (0 : ℝ) < p i := by exact_mod_cast (show 0 < p i by have := hp i; omega)
    have hP : (0 : ℝ) < (p i : ℝ) ^ (l ^ 2) := pow_pos hp0 _
    rcases Nat.eq_zero_or_pos l with hl0 | hlpos
    · subst hl0
      have e : (((n : ℤ) - n0 : ℤ) : ℝ) / (p i : ℝ) ^ (0 ^ 2) = (((n : ℤ) - n0 : ℤ) : ℝ) := by
        simp
      rw [e, round_intCast, sub_self, abs_zero]
      exact hε
    rcases le_or_gt l (J i) with hl | hl
    · set c : C := ⟨i, ⟨l - 1, by omega⟩⟩ with hc
      have hQc : (Q c : ℝ) = (p i : ℝ) ^ (l ^ 2) := by
        have : l - 1 + 1 = l := by omega
        simp only [hQ, hc, this]
        push_cast
        rfl
      have h1 := (mem_filter.mp hnS).2 c
      have h2 := (mem_filter.mp hn0S).2 c
      set u := x n c - ((θ c : ℕ) : ℝ) / T with hu
      set v := x n0 c - ((θ c : ℕ) : ℝ) / T with hv
      have e : (((n : ℤ) - n0 : ℤ) : ℝ) / (p i : ℝ) ^ (l ^ 2)
          = (Int.fract u - Int.fract v) + ((⌊u⌋ - ⌊v⌋ : ℤ) : ℝ) := by
        have e1 : (((n : ℤ) - n0 : ℤ) : ℝ) / (p i : ℝ) ^ (l ^ 2) = u - v := by
          rw [hu, hv, hx]
          simp only
          rw [hQc]
          push_cast
          ring
        have e2 := Int.floor_add_fract u
        have e3 := Int.floor_add_fract v
        rw [e1]
        push_cast
        linarith
      rw [e]
      refine lt_of_le_of_lt (round_le _ (⌊u⌋ - ⌊v⌋)) ?_
      rw [add_sub_cancel_right, abs_lt]
      have := Int.fract_nonneg u
      have := Int.fract_nonneg v
      exact ⟨by linarith, by linarith⟩
    · have hsm := hJ i l hl
      refine lt_of_le_of_lt (round_le _ 0) ?_
      rw [Int.cast_zero, sub_zero, abs_of_nonneg (div_nonneg ?_ hP.le), div_lt_iff₀ hP]
      · have h1 : (((n : ℤ) - n0 : ℤ) : ℝ) ≤ Y := by
          have : ((n : ℤ) - n0) ≤ (Y : ℤ) := by omega
          exact_mod_cast this
        exact lt_of_le_of_lt h1 hsm
      · have : (0 : ℤ) ≤ (n : ℤ) - n0 := by omega
        exact_mod_cast this
  have e : k0 + ((n : ℤ) - n0) - b i = (k0 - b i) + ((n : ℤ) - n0) := by ring
  rw [e]
  exact (h0 i).add hsmall

set_option maxHeartbeats 2000000 in
/-- **Lower bound.** -/
theorem count_lower_M43 {s : ℕ} (p : Fin s → ℕ) (hp : ∀ i, 2 ≤ p i) (b : Fin s → ℤ)
    (r : ℝ) (hr : 0 < r) (hr2 : r < 1 / 2)
    (hD : ∀ η : ℝ, 0 < η → ∃ k0 : ℤ, ∀ i, Small (p i) η (k0 - b i))
    (c : ℝ) (hc : (∑ i, 1 / Real.sqrt (Real.log (p i))) * Real.log (1 / r) < c) :
    ∀ᶠ X : ℕ in atTop, ∃ W : Finset ℤ,
      (∀ k ∈ W, 1 ≤ k ∧ k ≤ (X : ℤ) ∧ ∀ i, Small (p i) r (k - b i)) ∧
      (X : ℝ) * Real.exp (-c * Real.sqrt (Real.log X)) ≤ W.card := by
  classical
  set A : ℝ := ∑ i, 1 / Real.sqrt (Real.log (p i)) with hA
  have hlp : ∀ i, 0 < Real.log (p i) := fun i =>
    Real.log_pos (by exact_mod_cast (show 1 < p i by have := hp i; omega))
  have hA0 : 0 ≤ A := sum_nonneg (fun i _ => by positivity)
  -- a slightly smaller radius still satisfies the inequality
  obtain ⟨e', he'0, he'r, he'c⟩ : ∃ e' : ℝ, 0 < e' ∧ e' < r ∧ A * Real.log (1 / e') < c := by
    have hcont : ContinuousAt (fun t : ℝ => A * Real.log (1 / t)) r := by
      refine continuousAt_const.mul (ContinuousAt.log ?_ ?_)
      · exact continuousAt_const.div continuousAt_id hr.ne'
      · exact (one_div_pos.mpr hr).ne'
    have hev := hcont.eventually_lt_const hc
    obtain ⟨d, hd0, hd⟩ := Metric.eventually_nhds_iff.mp hev
    set t := r - min (d / 2) (r / 2) with ht
    have hm0 : 0 < min (d / 2) (r / 2) := lt_min (by linarith) (by linarith)
    have hm1 : min (d / 2) (r / 2) ≤ d / 2 := min_le_left _ _
    have hm2 : min (d / 2) (r / 2) ≤ r / 2 := min_le_right _ _
    refine ⟨t, by rw [ht]; linarith, by rw [ht]; linarith, hd ?_⟩
    rw [Real.dist_eq, ht, abs_lt]
    exact ⟨by linarith, by linarith⟩
  set ε : ℝ := (e' + r) / 2 with hε
  set η : ℝ := r - ε with hη
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε ≤ 1 := by rw [hε]; linarith
  have hεe : 0 < ε - e' := by rw [hε]; linarith
  have hη0 : 0 < η := by rw [hη, hε]; linarith
  set T : ℕ := ⌈1 / (ε - e')⌉₊ + 1 with hT
  have hT0 : 0 < T := by omega
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT0
  have hFT : e' ≤ (⌊ε * T⌋₊ : ℝ) / T := by
    rw [le_div_iff₀ hTr]
    have h1 : 1 / (ε - e') ≤ (T : ℝ) := by
      have := Nat.le_ceil (1 / (ε - e'))
      rw [hT]; push_cast; linarith
    have h2 : 1 ≤ (T : ℝ) * (ε - e') := (div_le_iff₀ hεe).mp h1
    have h3 := Nat.lt_floor_add_one (ε * T)
    nlinarith
  obtain ⟨k0, hk0⟩ := hD η hη0
  set K : ℕ := k0.natAbs with hK
  set c0 : ℝ := A * Real.log (1 / e') with hc0
  have hc00 : 0 ≤ c0 := by
    refine mul_nonneg hA0 (Real.log_nonneg ?_)
    rw [le_div_iff₀ he'0]; linarith
  set K1 : ℝ := Real.exp (-c0 * Real.sqrt (Real.log (1 / ε))) with hK1
  have hK10 : 0 < K1 := Real.exp_pos _
  have hsqrt : Tendsto (fun X : ℕ => Real.sqrt (Real.log X)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  -- first condition: the margin between `c0` and `c`
  have hev1 : ∀ᶠ X : ℕ in atTop, Real.exp (-(c - c0) * Real.sqrt (Real.log X)) ≤ K1 / 4 := by
    have h1 : Tendsto (fun X : ℕ => (c - c0) * Real.sqrt (Real.log X)) atTop atTop :=
      hsqrt.const_mul_atTop (by linarith)
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    have h3 := h2.eventually_le_const (show (0 : ℝ) < K1 / 4 by positivity)
    filter_upwards [h3] with X hX
    have e : -(c - c0) * Real.sqrt (Real.log X) = -((c - c0) * Real.sqrt (Real.log X)) := by
      ring
    rw [e]
    exact hX
  -- second condition: the main term is large
  have hev2 : ∀ᶠ X : ℕ in atTop,
      (1 + K : ℝ) ≤ K1 / 4 * ((X : ℝ) * Real.exp (-c0 * Real.sqrt (Real.log X))) := by
    have h1 : ∀ᶠ X : ℕ in atTop, c0 + 1 ≤ Real.sqrt (Real.log X) :=
      hsqrt.eventually_ge_atTop _
    have h2 : ∀ᶠ X : ℕ in atTop, (1 + K : ℝ) * 4 / K1 ≤ Real.exp (Real.sqrt (Real.log X)) :=
      (Real.tendsto_exp_atTop.comp hsqrt).eventually_ge_atTop _
    filter_upwards [h1, h2, eventually_ge_atTop 1] with X hX1 hX2 hX3
    set u := Real.sqrt (Real.log X) with hu
    have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX3
    have hlog : 0 ≤ Real.log X := Real.log_nonneg hXr
    have hu2 : u ^ 2 = Real.log X := Real.sq_sqrt hlog
    have hu1 : 1 ≤ u := by linarith
    have h3 : Real.exp u ≤ (X : ℝ) * Real.exp (-c0 * u) := by
      have e : (X : ℝ) = Real.exp (u ^ 2) := by
        rw [hu2, Real.exp_log (by linarith)]
      rw [e, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have h4 := le_trans hX2 h3
    rw [div_le_iff₀ hK10] at h4
    nlinarith
  filter_upwards [hev1, hev2, eventually_ge_atTop (2 * K + 2)] with X h1 h2 hX
  set Y : ℕ := X - K with hY
  have hY1 : 1 ≤ Y := by omega
  have hYX : Y ≤ X := by omega
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
  set Lg : ℝ := Real.log (Y / ε) with hLg
  have hYe : (1 : ℝ) ≤ Y / ε := by
    rw [le_div_iff₀ hε0]; linarith
  have hLg0 : 0 ≤ Lg := Real.log_nonneg hYe
  set J : Fin s → ℕ := fun i => ⌊Real.sqrt (Lg / Real.log (p i))⌋₊ with hJdef
  have hJ : ∀ i n, J i < n → (Y : ℝ) < ε * (p i : ℝ) ^ (n ^ 2) := by
    intro i n hn
    have hp0 : (0 : ℝ) < p i := by exact_mod_cast (show 0 < p i by have := hp i; omega)
    have h3 : Real.sqrt (Lg / Real.log (p i)) < n := by
      have h4 := Nat.lt_floor_add_one (Real.sqrt (Lg / Real.log (p i)))
      have h5 : ((J i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at h5
      simp only [hJdef] at h5
      linarith
    have h6 : Lg / Real.log (p i) < (n : ℝ) ^ 2 := by
      have h7 := Real.sq_sqrt (div_nonneg hLg0 (hlp i).le)
      have h8 := Real.sqrt_nonneg (Lg / Real.log (p i))
      nlinarith
    have h9 : Lg < Real.log ((p i : ℝ) ^ (n ^ 2)) := by
      rw [Real.log_pow]
      push_cast
      exact (div_lt_iff₀ (hlp i)).mp h6
    have h10 : (Y : ℝ) / ε < (p i : ℝ) ^ (n ^ 2) :=
      (Real.log_lt_log_iff (by linarith) (pow_pos hp0 _)).mp h9
    rw [mul_comm]
    exact (div_lt_iff₀ hε0).mp h10
  obtain ⟨W0, hW0, hcard0⟩ := box_M43 p hp b k0 η ε hε0 hε1 hk0 Y T hT0 J hJ
  set W : Finset ℤ := W0.filter (fun k => 1 ≤ k) with hWdef
  have hK0 : k0 ≤ (K : ℤ) ∧ -(K : ℤ) ≤ k0 := by
    rw [hK]; omega
  refine ⟨W, ?_, ?_⟩
  · intro k hk
    obtain ⟨hk0W, hk1⟩ := mem_filter.mp hk
    obtain ⟨_, hk3, hk4⟩ := hW0 k hk0W
    refine ⟨hk1, by omega, fun i => ?_⟩
    have e : η + ε = r := by rw [hη]; ring
    have := hk4 i
    rwa [e] at this
  have hlost : W0.card ≤ W.card + K := by
    have hsplit := card_filter_add_card_filter_not (s := W0) (fun k : ℤ => 1 ≤ k)
    have hbad : (W0.filter (fun k : ℤ => ¬ 1 ≤ k)).card ≤ K := by
      have hsub : W0.filter (fun k : ℤ => ¬ 1 ≤ k) ⊆ Ioc k0 0 := by
        intro k hk
        obtain ⟨h3, h4⟩ := mem_filter.mp hk
        rw [mem_Ioc]
        exact ⟨(hW0 k h3).1, by omega⟩
      refine le_trans (card_le_card hsub) ?_
      rw [Int.card_Ioc]
      omega
    rw [hWdef]
    omega
  have hm : ((∑ i, J i : ℕ) : ℝ) ≤ A * Real.sqrt Lg := by
    push_cast
    rw [hA, sum_mul]
    refine sum_le_sum (fun i _ => ?_)
    refine le_trans (Nat.floor_le (Real.sqrt_nonneg _)) (le_of_eq ?_)
    rw [Real.sqrt_div hLg0]
    ring
  have hsq : Real.sqrt Lg ≤ Real.sqrt (Real.log X) + Real.sqrt (Real.log (1 / ε)) := by
    have h3 : 0 ≤ Real.log (1 / ε) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ hε0]; linarith
    have h4 : 0 ≤ Real.log X := Real.log_nonneg (by
      have : 1 ≤ X := by omega
      exact_mod_cast this)
    have h5 : Lg ≤ Real.log X + Real.log (1 / ε) := by
      have hXr : (0 : ℝ) < X := by
        have : 0 < X := by omega
        exact_mod_cast this
      rw [← Real.log_mul hXr.ne' (one_div_pos.mpr hε0).ne', hLg]
      refine Real.log_le_log (by linarith) ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hYX) hε0.le
    rw [Real.sqrt_le_left (by positivity)]
    have h6 := Real.sq_sqrt h3
    have h7 := Real.sq_sqrt h4
    have h8 := mul_nonneg (Real.sqrt_nonneg (Real.log X)) (Real.sqrt_nonneg (Real.log (1 / ε)))
    nlinarith
  have hpow : K1 * Real.exp (-c0 * Real.sqrt (Real.log X))
      ≤ ((⌊ε * T⌋₊ : ℝ) / T) ^ (∑ i, J i) := by
    have h3 : e' ^ (∑ i, J i) ≤ ((⌊ε * T⌋₊ : ℝ) / T) ^ (∑ i, J i) :=
      pow_le_pow_left₀ he'0.le hFT _
    refine le_trans ?_ h3
    have e : e' ^ (∑ i, J i) = Real.exp (((∑ i, J i : ℕ) : ℝ) * Real.log e') := by
      rw [Real.exp_nat_mul, Real.exp_log he'0]
    rw [e, hK1, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hl : Real.log e' = -Real.log (1 / e') := by
      rw [one_div, Real.log_inv, neg_neg]
    have hl0 : 0 ≤ Real.log (1 / e') := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ he'0]; linarith
    have h4 : ((∑ i, J i : ℕ) : ℝ) * Real.log (1 / e')
        ≤ c0 * (Real.sqrt (Real.log X) + Real.sqrt (Real.log (1 / ε))) := by
      calc ((∑ i, J i : ℕ) : ℝ) * Real.log (1 / e')
          ≤ (A * Real.sqrt Lg) * Real.log (1 / e') := mul_le_mul_of_nonneg_right hm hl0
        _ = c0 * Real.sqrt Lg := by rw [hc0]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq hc00
    rw [hl, mul_neg]
    linarith
  have hXr : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hhalf : (X : ℝ) / 2 ≤ (Y : ℝ) + 1 := by
    have h3 : X ≤ 2 * (Y + 1) := by omega
    have h4 : (X : ℝ) ≤ 2 * ((Y : ℝ) + 1) := by exact_mod_cast h3
    linarith
  set Z : ℝ := (X : ℝ) * Real.exp (-c0 * Real.sqrt (Real.log X)) with hZ
  have hZ0 : 0 ≤ Z := mul_nonneg hXr (Real.exp_pos _).le
  have hmain : K1 / 2 * Z ≤ ((Y : ℝ) + 1) * ((⌊ε * T⌋₊ : ℝ) / T) ^ (∑ i, J i) := by
    have e : K1 / 2 * Z = ((X : ℝ) / 2) * (K1 * Real.exp (-c0 * Real.sqrt (Real.log X))) := by
      rw [hZ]; ring
    rw [e]
    exact mul_le_mul hhalf hpow (by positivity) (by positivity)
  have hWr : ((W0.card : ℕ) : ℝ) ≤ (W.card : ℝ) + K := by exact_mod_cast hlost
  have hfinal : (X : ℝ) * Real.exp (-c * Real.sqrt (Real.log X)) ≤ K1 / 4 * Z := by
    have e : (X : ℝ) * Real.exp (-c * Real.sqrt (Real.log X))
        = Real.exp (-(c - c0) * Real.sqrt (Real.log X)) * Z := by
      rw [hZ, mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h1 hZ0
  linarith

/-- The lower bound for three chains, from the hypotheses of `diagonal_density`. -/
theorem count_lower_three_M43 (p : Fin 3 → ℕ) (hp : ∀ i, 2 ≤ p i) (h01 : p 0 < p 1)
    (h12 : p 1 < p 2) (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (hM : ThreePrimesMainM28.TwoLogForms p) (hS : ThreePrimesMainM28.TwoTermSeparation p)
    (hGS : ThreePrimesRaysM17.NotQuadratic
      (Real.sqrt (Real.log (p 0)) / Real.sqrt (Real.log (p 1))))
    (b : Fin 3 → ℤ) (r : ℝ) (hr : 0 < r) (hr2 : r < 1 / 2)
    (c : ℝ) (hc : (∑ i, 1 / Real.sqrt (Real.log (p i))) * Real.log (1 / r) < c) :
    ∀ᶠ X : ℕ in atTop, ∃ W : Finset ℤ,
      (∀ k ∈ W, 1 ≤ k ∧ k ≤ (X : ℤ) ∧ ∀ i, Small (p i) r (k - b i)) ∧
      (X : ℝ) * Real.exp (-c * Real.sqrt (Real.log X)) ≤ W.card := by
  refine count_lower_M43 p hp b r hr hr2 (fun η hη => ?_) c hc
  obtain ⟨k, hk⟩ := ThreePrimesMainM28.diagonal_density p hp h01 h12 hco hM hS hGS b η hη
  exact ⟨k, fun i n => hk i n⟩

end ThreePrimesCountM43
