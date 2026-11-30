import LeanCheck.ThreePrimesConsequencesM38

/-!
# ThreePrimesCharactersM40: continuous characters, the gcd limit and the pair bound

Completes `ThreePrimesConsequencesM38`.

* `continuous_one_iff`: `k ↦ k x` is continuous for the metric of one base `b ≥ 2` if and only if
  `x = a / b ^ N`.  No density and no primality is needed.
* `continuous_iff`: for a finite family with diagonal density, `k ↦ k x` is continuous for the joint
  metric if and only if `x` is, modulo `1`, a sum of such numbers, one for each base.
* `log_gcd_tendsto`: `log (∏ p ^ a_p²) / log² (1/δ)` tends to `∑ 1 / (4 log p)` as `δ → 0+`.
* `pair_uniform_of_triples`: for two distinct primes, the bound independent of the modulus, from
  the three classical hypotheses of `ThreePrimesMainM28` for the triples with a large third prime.
-/

namespace ThreePrimesCharactersM40

open Real Finset Filter Topology TwoPrimesEffective ThreePrimesThirdPrimeM35
  ThreePrimesConsequencesM38

/-- Continuity at `0` of the character `k ↦ k x` for the joint metric of the family `p`. -/
def Cont {ι : Type*} (p : ι → ℕ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℤ, (∀ i, Near (p i) δ k) → dist1 ((k : ℝ) * x) < ε

lemma dist1_int_add (m : ℤ) (x : ℝ) : dist1 ((m : ℝ) + x) = dist1 x := by
  unfold ThreePrimesThirdPrimeM35.dist1
  rw [add_comm (m : ℝ) x, round_add_intCast]
  congr 1
  push_cast; ring

lemma dist1_add_int (x : ℝ) (m : ℤ) : dist1 (x + (m : ℝ)) = dist1 x := by
  rw [add_comm, dist1_int_add]

lemma dist1_of_abs_le_half {y : ℝ} (h : |y| ≤ 1 / 2) : dist1 y = |y| := by
  refine le_antisymm ?_ ?_
  · have := dist1_le y 0
    rwa [Int.cast_zero, sub_zero] at this
  · unfold ThreePrimesThirdPrimeM35.dist1
    rcases eq_or_ne (round y) 0 with h0 | h0
    · rw [h0, Int.cast_zero, sub_zero]
    · have h1 : (1 : ℝ) ≤ |((round y : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs h0
      have h2 := abs_sub_abs_le_abs_sub ((round y : ℤ) : ℝ) y
      rw [abs_sub_comm] at h2
      linarith

/-- If all multiples `d y`, `1 ≤ d ≤ J`, are close to integers, then `y` is very close. -/
lemma dist1_lt_div {y c : ℝ} (hc : c ≤ 1 / 4) {J : ℕ} (hJ : 1 ≤ J)
    (h : ∀ d : ℕ, 1 ≤ d → d ≤ J → dist1 ((d : ℝ) * y) < c) : (J : ℝ) * dist1 y < c := by
  set z : ℝ := y - round y with hz
  have hv : dist1 y = |z| := rfl
  have hd : ∀ d : ℕ, dist1 ((d : ℝ) * y) = dist1 ((d : ℝ) * z) := by
    intro d
    have e : (d : ℝ) * y = (d : ℝ) * z + (((d : ℤ) * round y : ℤ) : ℝ) := by
      rw [hz]; push_cast; ring
    rw [e, dist1_add_int]
  have key : ∀ d : ℕ, 1 ≤ d → d ≤ J → (d : ℝ) * |z| < c := by
    intro d hd1
    induction d, hd1 using Nat.le_induction with
    | base =>
      intro _
      have h1 := h 1 le_rfl hJ
      rw [Nat.cast_one, one_mul] at h1
      rw [Nat.cast_one, one_mul, ← hv]
      exact h1
    | succ n hn ih =>
      intro hnJ
      have h1 := ih (by omega)
      have h2 : |z| < c := by
        have := h 1 le_rfl hJ
        rwa [Nat.cast_one, one_mul, hv] at this
      have h3 : |((n + 1 : ℕ) : ℝ) * z| = ((n + 1 : ℕ) : ℝ) * |z| := by
        rw [abs_mul, Nat.abs_cast]
      have h4 : |((n + 1 : ℕ) : ℝ) * z| ≤ 1 / 2 := by
        rw [h3]; push_cast; linarith
      have h5 := h (n + 1) (by omega) hnJ
      rw [hd, dist1_of_abs_le_half h4, h3] at h5
      exact h5
  rw [hv]
  exact key J hJ le_rfl

lemma near_of_small {b : ℕ} {s δ : ℝ} {k : ℤ} (h : Small b s k) (hs : s ≤ δ) : Near b δ k :=
  fun n => lt_of_lt_of_le (h n) hs

/-- **One base.** -/
theorem continuous_one_iff {b : ℕ} (hb : 2 ≤ b) (x : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℤ, Near b δ k → dist1 ((k : ℝ) * x) < ε)
      ↔ ∃ (N : ℕ) (a : ℤ), x = (a : ℝ) / (b : ℝ) ^ N := by
  have hbp := base_pos hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  constructor
  swap
  · rintro ⟨N, a, rfl⟩ ε hε
    refine ⟨1 / (b : ℝ) ^ (N ^ 2), by positivity, fun k hk => ?_⟩
    have h1 : (b : ℤ) ^ (N ^ 2) ∣ k := dvd_of_dist1_lt_pow k hb (hk N)
    have h2 : (b : ℤ) ^ N ∣ k :=
      dvd_trans (pow_dvd_pow _ (Nat.le_self_pow two_ne_zero N)) h1
    obtain ⟨c, hc⟩ := h2
    have e : (k : ℝ) * ((a : ℝ) / (b : ℝ) ^ N) = (((c * a : ℤ)) : ℝ) := by
      rw [hc]
      push_cast
      have := (pow_pos hbp N).ne'
      field_simp
    rw [e, dist1_int]
    exact hε
  · intro h
    obtain ⟨δ, hδ, hcont⟩ := h (1 / 10) (by norm_num)
    obtain ⟨D, hD⟩ := exists_nat_gt (1 / δ)
    have hDpos : (0 : ℝ) < D := lt_trans (by positivity) hD
    have hD1 : 1 ≤ D := by exact_mod_cast hDpos
    have hDδ : 1 / (D : ℝ) ≤ δ := by
      rw [div_le_iff₀ hDpos]
      rw [div_lt_iff₀ hδ] at hD
      linarith
    -- the digit elements, with several levels
    have hball : ∀ (F : Finset ℕ) (d : ℕ → ℤ),
        (∀ n ∈ F, |d n| ≤ ((b ^ (2 * n + 1) / (2 * D) : ℕ) : ℤ)) →
        dist1 (((∑ n ∈ F, (b : ℤ) ^ (n ^ 2) * d n : ℤ) : ℝ) * x) < 1 / 10 := by
      intro F d hd
      set L : ℕ := F.sup id + 1 with hL
      set v : Fin L → ℤ := fun n => if (n : ℕ) ∈ F then d n else 0 with hv
      have hmem : v ∈ vectors b D L := by
        rw [vectors, Fintype.mem_piFinset]
        intro n
        rw [Finset.mem_Icc]
        apply abs_le.mp
        by_cases hn : (n : ℕ) ∈ F
        · simp only [hv, if_pos hn]
          exact hd n hn
        · simp only [hv, if_neg hn, abs_zero]
          positivity
      have hsum : value b v = ∑ n ∈ F, (b : ℤ) ^ (n ^ 2) * d n := by
        unfold value
        have e1 : ∑ n : Fin L, (b : ℤ) ^ ((n : ℕ) ^ 2) * v n
            = ∑ n ∈ Finset.range L, (b : ℤ) ^ (n ^ 2) * (if n ∈ F then d n else 0) :=
          Fin.sum_univ_eq_sum_range
            (fun n => (b : ℤ) ^ (n ^ 2) * (if n ∈ F then d n else 0)) L
        rw [e1]
        have hsub : F ⊆ Finset.range L := by
          intro n hn
          rw [Finset.mem_range, hL]
          exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
        rw [← Finset.sum_subset hsub (fun n _ hn => by rw [if_neg hn, mul_zero])]
        exact Finset.sum_congr rfl (fun n hn => by rw [if_pos hn])
      have hsmall := small_value hb hD1 hmem
      rw [hsum] at hsmall
      exact hcont _ (near_of_small hsmall hDδ)
    set J : ℕ → ℕ := fun n => b ^ (2 * n + 1) / (2 * D) with hJ
    set z : ℕ → ℝ := fun n => (b : ℝ) ^ (n ^ 2) * x - round ((b : ℝ) ^ (n ^ 2) * x) with hz
    have hzhalf : ∀ n, |z n| ≤ 1 / 2 := fun n => abs_sub_round _
    -- beyond `n0` the digits are non-empty
    obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, ∀ n, n0 ≤ n → 1 ≤ J n := by
      refine ⟨2 * D, fun n hn => ?_⟩
      have h1 : 2 * D ≤ b ^ (2 * n + 1) := by
        have h2 : 2 * n + 1 < 2 ^ (2 * n + 1) := Nat.lt_two_pow_self
        have h3 : 2 ^ (2 * n + 1) ≤ b ^ (2 * n + 1) := Nat.pow_le_pow_left hb _
        omega
      exact (Nat.one_le_div_iff (by omega)).mpr h1
    have hJup : ∀ n, 1 ≤ J n → (b : ℝ) ^ (2 * n + 1) ≤ 4 * D * J n := by
      intro n hn
      have h1 : b ^ (2 * n + 1) < 2 * D * (J n + 1) := by
        have := Nat.lt_div_mul_add (a := b ^ (2 * n + 1)) (b := 2 * D) (by omega)
        simp only [hJ]
        nlinarith
      have h2 : b ^ (2 * n + 1) ≤ 4 * D * J n := by nlinarith
      exact_mod_cast h2
    have hzsmall : ∀ n, n0 ≤ n → (J n : ℝ) * |z n| < 1 / 10 := by
      intro n hn
      have hmul : ∀ d : ℕ, 1 ≤ d → d ≤ J n →
          dist1 ((d : ℝ) * ((b : ℝ) ^ (n ^ 2) * x)) < 1 / 10 := by
        intro d _ hd
        have := hball {n} (fun _ => (d : ℤ)) (fun m hm => by
          rw [Finset.mem_singleton] at hm
          subst hm
          rw [Nat.abs_cast]
          exact_mod_cast hd)
        rw [Finset.sum_singleton] at this
        have e : ((((b : ℤ) ^ (n ^ 2) * (d : ℤ) : ℤ)) : ℝ) * x
            = (d : ℝ) * ((b : ℝ) ^ (n ^ 2) * x) := by push_cast; ring
        rwa [e] at this
      exact dist1_lt_div (by norm_num) (hn0 n hn) hmul
    have hz10 : ∀ n, n0 ≤ n → |z n| < 1 / 10 := by
      intro n hn
      have h1 : (1 : ℝ) ≤ J n := by exact_mod_cast hn0 n hn
      exact lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) h1) (hzsmall n hn)
    -- the carry from one level to the next
    set c : ℕ → ℤ := fun n => round ((b : ℝ) ^ ((n + 1) ^ 2) * x)
      - (b : ℤ) ^ (2 * n + 1) * round ((b : ℝ) ^ (n ^ 2) * x) with hc
    have hstep : ∀ n, (b : ℝ) ^ (2 * n + 1) * z n = (c n : ℝ) + z (n + 1) := by
      intro n
      have e : (b : ℝ) ^ ((n + 1) ^ 2) = (b : ℝ) ^ (2 * n + 1) * (b : ℝ) ^ (n ^ 2) := by
        rw [← pow_add]; congr 1; ring
      simp only [hz, hc]
      push_cast
      rw [e]
      ring
    -- only finitely many carries
    have hfin : ∃ N, n0 ≤ N ∧ ∀ n, N ≤ n → c n = 0 := by
      by_contra hcon
      have hinf : ∀ N, ∃ n, N ≤ n ∧ n0 ≤ n ∧ c n ≠ 0 := by
        intro N
        by_contra h'
        refine hcon ⟨max N n0, le_max_right _ _, fun n hn => ?_⟩
        by_contra hc0
        exact h' ⟨n, le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hn, hc0⟩
      set w : ℕ → ℝ := fun n => (J n : ℝ) * |z n| with hw
      have hwlow : ∀ n, n0 ≤ n → c n ≠ 0 → 1 / (8 * (D : ℝ)) ≤ w n := by
        intro n hn hcn
        have h1 : (1 : ℝ) ≤ |(c n : ℝ)| := by exact_mod_cast Int.one_le_abs hcn
        have h2 := hz10 (n + 1) (by omega)
        have h3 : 1 / 2 ≤ |(b : ℝ) ^ (2 * n + 1) * z n| := by
          rw [hstep]
          have := abs_sub_abs_le_abs_add (c n : ℝ) (z (n + 1))
          linarith
        rw [abs_mul, abs_of_pos (pow_pos hbp _)] at h3
        have h4 := mul_le_mul_of_nonneg_right (hJup n (hn0 n hn)) (abs_nonneg (z n))
        have h5 : 1 / 2 ≤ 4 * (D : ℝ) * w n := by
          simp only [hw]
          calc (1 : ℝ) / 2 ≤ _ := h3
            _ ≤ 4 * D * J n * |z n| := h4
            _ = 4 * D * (J n * |z n|) := by ring
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hgrow : ∀ M : ℕ, ∃ F : Finset ℕ, (∀ n ∈ F, n0 ≤ n ∧ c n ≠ 0)
          ∧ (1 / 10 ≤ ∑ n ∈ F, w n ∨ (M : ℝ) * (1 / (8 * D)) ≤ ∑ n ∈ F, w n)
          ∧ ∑ n ∈ F, w n < 1 / 5 := by
        intro M
        induction M with
        | zero => exact ⟨∅, by simp, Or.inr (by simp), by norm_num⟩
        | succ M ih =>
          obtain ⟨F, hF, hor, hlt⟩ := ih
          by_cases hbig : 1 / 10 ≤ ∑ n ∈ F, w n
          · exact ⟨F, hF, Or.inl hbig, hlt⟩
          · have hlow := hor.resolve_left hbig
            obtain ⟨n, hnF, hn, hcn⟩ := hinf (F.sup id + 1)
            have hnotin : n ∉ F := by
              intro hm
              have := Finset.le_sup (f := id) hm
              simp only [id] at this
              omega
            refine ⟨insert n F, ?_, Or.inr ?_, ?_⟩
            · intro m hm
              rcases Finset.mem_insert.mp hm with rfl | hm
              · exact ⟨hn, hcn⟩
              · exact hF m hm
            · rw [Finset.sum_insert hnotin]
              have := hwlow n hn hcn
              push_cast
              nlinarith
            · rw [Finset.sum_insert hnotin]
              have h1 := hzsmall n hn
              have h2 := not_le.mp hbig
              simp only [hw] at h2 ⊢
              linarith
      obtain ⟨M, hM⟩ := exists_nat_gt (2 * (D : ℝ))
      obtain ⟨F, hF, hor, hlt⟩ := hgrow M
      have hsum : 1 / 10 ≤ ∑ n ∈ F, w n := by
        rcases hor with h1 | h1
        · exact h1
        · refine le_trans ?_ h1
          rw [mul_one_div, le_div_iff₀ (by positivity)]
          linarith
      set d : ℕ → ℤ := fun n => if 0 ≤ z n then (J n : ℤ) else -(J n : ℤ) with hd
      have hdz : ∀ n, (d n : ℝ) * z n = w n := by
        intro n
        simp only [hd, hw]
        split_ifs with h0
        · rw [abs_of_nonneg h0]; push_cast; ring
        · rw [abs_of_neg (not_le.mp h0)]; push_cast; ring
      have hdle : ∀ n ∈ F, |d n| ≤ ((J n : ℕ) : ℤ) := by
        intro n _
        simp only [hd]
        split_ifs
        · rw [Nat.abs_cast]
        · rw [abs_neg, Nat.abs_cast]
      have h1 := hball F d hdle
      have e : (((∑ n ∈ F, (b : ℤ) ^ (n ^ 2) * d n : ℤ)) : ℝ) * x
          = (∑ n ∈ F, w n) + (((∑ n ∈ F, d n * round ((b : ℝ) ^ (n ^ 2) * x) : ℤ)) : ℝ) := by
        push_cast
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [← hdz n]
        simp only [hz]
        ring
      rw [e, dist1_add_int] at h1
      have h0 : 0 ≤ ∑ n ∈ F, w n := le_trans (by norm_num) hsum
      rw [dist1_of_abs_le_half (by rw [abs_of_nonneg h0]; linarith), abs_of_nonneg h0] at h1
      linarith
    -- no carries: the fractional part at level `N` vanishes
    obtain ⟨N, hN, hc0⟩ := hfin
    have hzN : z N = 0 := by
      by_contra h0
      have hpos : 0 < |z N| := abs_pos.mpr h0
      have hgeo : ∀ m : ℕ, (2 : ℝ) ^ m * |z N| ≤ |z (N + m)| := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have h1 := hstep (N + m)
          rw [hc0 _ (Nat.le_add_right _ _), Int.cast_zero, zero_add] at h1
          have h2 : |z (N + m + 1)| = (b : ℝ) ^ (2 * (N + m) + 1) * |z (N + m)| := by
            rw [← h1, abs_mul, abs_of_pos (pow_pos hbp _)]
          have h3 : (2 : ℝ) ≤ (b : ℝ) ^ (2 * (N + m) + 1) := by
            have h4 : (2 : ℝ) ≤ b := by exact_mod_cast hb
            exact le_trans h4 (le_self_pow₀ hb1 (by omega))
          rw [show N + (m + 1) = N + m + 1 from rfl, h2, pow_succ]
          have := mul_le_mul h3 ih (by positivity) (pow_nonneg hbp.le _)
          nlinarith
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / |z N|) (one_lt_two (α := ℝ))
      have h1 := hgeo m
      have h2 := hzhalf (N + m)
      rw [div_lt_iff₀ hpos] at hm
      linarith
    refine ⟨N ^ 2, round ((b : ℝ) ^ (N ^ 2) * x), ?_⟩
    have h1 : (b : ℝ) ^ (N ^ 2) * x = (round ((b : ℝ) ^ (N ^ 2) * x) : ℝ) := by
      have h2 := hzN
      simp only [hz] at h2
      linarith
    rw [eq_div_iff (pow_pos hbp _).ne', mul_comm]
    exact h1

lemma dist1_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    dist1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, dist1 (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [ThreePrimesThirdPrimeM35.dist1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (dist1_add _ _) (by linarith)

lemma dist1_intMul_le (m : ℤ) (x : ℝ) : dist1 ((m : ℝ) * x) ≤ |(m : ℝ)| * dist1 x := by
  refine le_trans (dist1_le _ (m * round x)) ?_
  have h : (m : ℝ) * x - (((m * round x : ℤ)) : ℝ) = m * (x - round x) := by push_cast; ring
  rw [h, abs_mul]
  exact le_rfl

lemma dist1_eq_norm (x : ℝ) : ‖(x : UnitAddCircle)‖ = dist1 x := by
  rw [UnitAddCircle.norm_eq]
  rfl

/-- **The characters of the joint metric** under diagonal density. -/
theorem continuous_iff {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, 2 ≤ p i)
    (hD : DiagDense p) (x : ℝ) :
    Cont p x ↔ ∃ y : ι → ℝ, (∀ i, ∃ (N : ℕ) (a : ℤ), y i = (a : ℝ) / (p i : ℝ) ^ N)
      ∧ ∃ m : ℤ, x = (∑ i, y i) + m := by
  classical
  constructor
  swap
  · rintro ⟨y, hy, m, rfl⟩ ε hε
    have hε' : 0 < ε / (Fintype.card ι + 1) := by positivity
    have h1 : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℤ, Near (p i) δ k →
        dist1 ((k : ℝ) * y i) < ε / (Fintype.card ι + 1) :=
      fun i => (continuous_one_iff (hp i) (y i)).mpr (hy i) _ hε'
    choose δ hδ hc using h1
    obtain ⟨d, hd, hdle⟩ := exists_pos_le δ hδ
    refine ⟨d, hd, fun k hk => ?_⟩
    have e : (k : ℝ) * ((∑ i, y i) + m) = (∑ i, (k : ℝ) * y i) + (((k * m : ℤ)) : ℝ) := by
      push_cast; rw [mul_add, Finset.mul_sum]
    rw [e, dist1_add_int]
    refine lt_of_le_of_lt (dist1_sum_le _ _) ?_
    have h2 : ∀ i ∈ (Finset.univ : Finset ι), dist1 ((k : ℝ) * y i) ≤ ε / (Fintype.card ι + 1) :=
      fun i _ => (hc i k (fun n => lt_of_lt_of_le (hk i n) (hdle i))).le
    refine lt_of_le_of_lt (Finset.sum_le_sum h2) ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc',
      div_lt_iff₀ (by positivity)]
    nlinarith
  · intro hx
    -- unit targets, base by base
    have hk : ∀ (n : ℕ) (j : ι), ∃ w : ℤ, ∀ i,
        Near (p i) (1 / ((n : ℝ) + 1)) (w - if i = j then 1 else 0) := by
      intro n j
      obtain ⟨w, hw⟩ := hD (fun i => if i = j then 1 else 0) (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨w, fun i m => hw i m⟩
    choose k hk using hk
    set s : ℕ → ι → UnitAddCircle := fun n j => (((k n j : ℝ) * x : ℝ) : UnitAddCircle) with hs
    obtain ⟨θ, -, φ, hφ, hlim⟩ :=
      (isCompact_univ (X := ι → UnitAddCircle)).tendsto_subseq (x := s) (fun n => Set.mem_univ _)
    have hlimj : ∀ j, Tendsto (fun n => s (φ n) j) atTop (𝓝 (θ j)) :=
      fun j => (tendsto_pi_nhds.mp hlim) j
    have h0 : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    have hsmall : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop, 1 / ((φ n : ℝ) + 1) < d :=
      fun d hd => h0.eventually_lt_const hd
    -- each limit is a continuous character for its own base
    have hθ : ∀ j, ∃ y : ℝ, (y : UnitAddCircle) = θ j ∧
        ∃ (N : ℕ) (a : ℤ), y = (a : ℝ) / (p j : ℝ) ^ N := by
      intro j
      obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (θ j)
      refine ⟨y, hy, (continuous_one_iff (hp j) y).mp (fun ε hε => ?_)⟩
      obtain ⟨δ0, hδ0, hc⟩ := hx (ε / 2) (by positivity)
      refine ⟨δ0 / 2, by positivity, fun m hm => ?_⟩
      have hb : ∀ᶠ n in atTop, ‖m • s (φ n) j‖ ≤ ε / 2 := by
        have hd : 0 < δ0 / (2 * (|(m : ℝ)| + 1)) := by positivity
        filter_upwards [hsmall _ hd] with n hn
        have hmn : |(m : ℝ)| * (1 / ((φ n : ℝ) + 1)) < δ0 / 2 := by
          have h1 := mul_lt_mul_of_pos_left hn (show (0 : ℝ) < |(m : ℝ)| + 1 by positivity)
          have h2 : (|(m : ℝ)| + 1) * (δ0 / (2 * (|(m : ℝ)| + 1))) = δ0 / 2 := by
            field_simp
          rw [h2] at h1
          refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h1
        have hball : ∀ i, Near (p i) δ0 (m * k (φ n) j) := by
          intro i l
          set t : ℤ := if i = j then 1 else 0 with ht
          have e : (((m * k (φ n) j : ℤ)) : ℝ) / (p i : ℝ) ^ (l ^ 2)
              = (m : ℝ) * ((((k (φ n) j - t : ℤ)) : ℝ) / (p i : ℝ) ^ (l ^ 2))
                + (((m * t : ℤ)) : ℝ) / (p i : ℝ) ^ (l ^ 2) := by
            push_cast; ring
          rw [e]
          have h1 : dist1 ((m : ℝ) * ((((k (φ n) j - t : ℤ)) : ℝ) / (p i : ℝ) ^ (l ^ 2)))
              < δ0 / 2 :=
            lt_of_le_of_lt (le_trans (dist1_intMul_le _ _)
              (mul_le_mul_of_nonneg_left (hk (φ n) j i l).le (abs_nonneg _))) hmn
          have h2 : dist1 ((((m * t : ℤ)) : ℝ) / (p i : ℝ) ^ (l ^ 2)) < δ0 / 2 := by
            by_cases hij : i = j
            · subst hij
              simp only [ht, if_true, mul_one]
              exact hm l
            · simp only [ht, if_neg hij, mul_zero, Int.cast_zero, zero_div]
              simp [ThreePrimesThirdPrimeM35.dist1, hδ0]
          exact lt_of_le_of_lt (dist1_add _ _) (by linarith)
        have h3 := hc _ hball
        have e : m • s (φ n) j = (((((m * k (φ n) j : ℤ)) : ℝ) * x : ℝ) : UnitAddCircle) := by
          simp only [hs]
          rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
          congr 1; push_cast; ring
        rw [e, dist1_eq_norm]
        exact h3.le
      have ht : Tendsto (fun n => ‖m • s (φ n) j‖) atTop (𝓝 ‖m • θ j‖) :=
        ((hlimj j).const_smul m).norm
      have hle : ‖m • θ j‖ ≤ ε / 2 := le_of_tendsto ht hb
      have e : ‖m • θ j‖ = dist1 ((m : ℝ) * y) := by
        rw [← hy, ← dist1_eq_norm, ← zsmul_eq_mul]
        rfl
      rw [e] at hle
      linarith
    choose y hy hyr using hθ
    -- the sum of the limits is `x`
    have hsum : (∑ j, θ j) = ((x : ℝ) : UnitAddCircle) := by
      have h1 : Tendsto (fun n => ∑ j, s (φ n) j) atTop (𝓝 (∑ j, θ j)) :=
        tendsto_finsetSum _ (fun j _ => hlimj j)
      have h2 : Tendsto (fun n => ∑ j, s (φ n) j) atTop (𝓝 ((x : ℝ) : UnitAddCircle)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine Metric.tendsto_atTop.mpr (fun ε hε => ?_)
        obtain ⟨δ0, hδ0, hc⟩ := hx ε hε
        have hd : 0 < δ0 / (Fintype.card ι + 1) := by positivity
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hsmall _ hd)
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_norm]
        have hball : ∀ i, Near (p i) δ0 ((∑ j, k (φ n) j) - 1) := by
          intro i l
          have e : ((((∑ j, k (φ n) j) - 1 : ℤ)) : ℝ) / (p i : ℝ) ^ (l ^ 2)
              = ∑ j, (((k (φ n) j - if i = j then 1 else 0 : ℤ)) : ℝ) / (p i : ℝ) ^ (l ^ 2) := by
            rw [← Finset.sum_div]
            congr 1
            have : (∑ j, (k (φ n) j - if i = j then (1 : ℤ) else 0))
                = (∑ j, k (φ n) j) - 1 := by
              rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
            rw [← this]
            push_cast
            rfl
          rw [e]
          refine lt_of_le_of_lt (dist1_sum_le _ _) ?_
          have h3 : ∀ j ∈ (Finset.univ : Finset ι),
              dist1 ((((k (φ n) j - if i = j then 1 else 0 : ℤ)) : ℝ) / (p i : ℝ) ^ (l ^ 2))
                ≤ 1 / ((φ n : ℝ) + 1) := fun j _ => (hk (φ n) j i l).le
          refine lt_of_le_of_lt (Finset.sum_le_sum h3) ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have h4 := hN n hn
          have h5 := mul_le_mul_of_nonneg_left h4.le (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
          refine lt_of_le_of_lt h5 ?_
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
        have h6 := hc _ hball
        have e : (∑ j, s (φ n) j) - ((x : ℝ) : UnitAddCircle)
            = (((((((∑ j, k (φ n) j) - 1 : ℤ))) : ℝ) * x : ℝ) : UnitAddCircle) := by
          have e1 : ((((((∑ j, k (φ n) j) - 1 : ℤ))) : ℝ) * x)
              = (∑ j, (k (φ n) j : ℝ) * x) - x := by
            push_cast; rw [sub_mul, one_mul, Finset.sum_mul]
          rw [e1, AddCircle.coe_sub]
          congr 1
          simp only [hs]
          exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
            (fun j => (k (φ n) j : ℝ) * x) Finset.univ).symm
        rw [e, dist1_eq_norm]
        exact h6
      exact tendsto_nhds_unique h1 h2
    refine ⟨y, hyr, ?_⟩
    have h1 : (((∑ j, y j : ℝ)) : UnitAddCircle) = ((x : ℝ) : UnitAddCircle) := by
      rw [← hsum]
      have e : (((∑ j, y j : ℝ)) : UnitAddCircle) = ∑ j, ((y j : ℝ) : UnitAddCircle) :=
        map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) y Finset.univ
      rw [e]
      exact Finset.sum_congr rfl (fun j _ => hy j)
    have h2 : (((x - ∑ j, y j : ℝ)) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, h1, sub_self]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h2
    refine ⟨m, ?_⟩
    rw [zsmul_eq_mul, mul_one] at hm
    linarith

/-- **The limit of the logarithm of the greatest common divisor.** -/
theorem log_gcd_tendsto {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, 2 ≤ p i) :
    Tendsto (fun δ : ℝ => log ((∏ i, p i ^ (aExp (p i) δ ^ 2) : ℕ) : ℝ) / log (1 / δ) ^ 2)
      (𝓝[>] 0) (𝓝 (∑ i, 1 / (4 * log (p i)))) := by
  have hL : Tendsto (fun δ : ℝ => log (1 / δ)) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun δ : ℝ => δ⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    refine (tendsto_log_atTop.comp h1).congr (fun δ => ?_)
    rw [Function.comp_apply, one_div]
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ log (1 / δ) := by
    have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ 1 :=
      nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [h1, h2, hL.eventually_ge_atTop 1] with δ a b c
    exact ⟨a, b, c⟩
  have hone : ∀ i, Tendsto
      (fun δ : ℝ => (aExp (p i) δ : ℝ) ^ 2 * log (p i) / log (1 / δ) ^ 2)
      (𝓝[>] 0) (𝓝 (1 / (4 * log (p i)))) := by
    intro i
    have hl : 0 < log (p i : ℝ) := log_pos (by exact_mod_cast (show 1 < p i by have := hp i; omega))
    have hg : Tendsto (fun δ : ℝ => (1 / 2 + log (p i) / 4) / log (1 / δ)) (𝓝[>] 0) (𝓝 0) :=
      hL.const_div_atTop _
    have hd : Tendsto (fun δ : ℝ => (aExp (p i) δ : ℝ) ^ 2 * log (p i) / log (1 / δ) ^ 2
        - 1 / (4 * log (p i))) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hg
      filter_upwards [hev] with δ h
      obtain ⟨hδ, hδ1, hL1⟩ := h
      set L : ℝ := log (1 / δ) with hLd
      have hLpos : 0 < L := lt_of_lt_of_le one_pos hL1
      have h1 := log_forced (hp i) hδ hδ1
      rw [← hLd] at h1
      have e : (aExp (p i) δ : ℝ) ^ 2 * log (p i) / L ^ 2 - 1 / (4 * log (p i))
          = ((aExp (p i) δ : ℝ) ^ 2 * log (p i) - L ^ 2 / (4 * log (p i))) / L ^ 2 := by
        have := hLpos.ne'
        have := hl.ne'
        field_simp
      rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hLpos 2),
        div_le_div_iff₀ (pow_pos hLpos 2) hLpos]
      have h2 : L / 2 + log (p i) / 4 ≤ (1 / 2 + log (p i) / 4) * L := by
        have := mul_le_mul_of_nonneg_left hL1 (show (0 : ℝ) ≤ log (p i) / 4 by positivity)
        nlinarith
      have h3 := mul_le_mul_of_nonneg_right (le_trans h1 h2) hLpos.le
      nlinarith
    have := hd.add_const (1 / (4 * log (p i)))
    simpa using this
  have hsum := tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ => hone i)
  refine hsum.congr (fun δ => ?_)
  have hne : ∀ i ∈ (Finset.univ : Finset ι), (((p i : ℝ)) ^ (aExp (p i) δ ^ 2)) ≠ 0 := by
    intro i _
    exact pow_ne_zero _ (base_pos (hp i)).ne'
  push_cast
  rw [log_prod hne, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [log_pow]
  push_cast
  ring

/-- Diagonal density does not depend on the order of the bases. -/
lemma diagDense_comp {ι κ : Type*} (p : ι → ℕ) (σ : κ ≃ ι) (h : DiagDense p) :
    DiagDense (p ∘ σ) := by
  intro z ε hε
  obtain ⟨w, hw⟩ := h (z ∘ σ.symm) ε hε
  refine ⟨w, fun i n => ?_⟩
  have := hw (σ i) n
  simpa using this

/-- The three classical hypotheses of `ThreePrimesMainM28` for a triple. -/
def Classical3 (p : Fin 3 → ℕ) : Prop :=
  ThreePrimesMainM28.TwoLogForms p ∧ ThreePrimesMainM28.TwoTermSeparation p
    ∧ ThreePrimesRaysM17.NotQuadratic (sqrt (log (p 0)) / sqrt (log (p 1)))

/-- **Pairs**, with the density of the two triples derived from M28. -/
theorem pair_uniform_of_triples {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    (H : ∀ s : ℕ, s.Prime → max a b < s → Classical3 ![min a b, max a b, s])
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ r : ℕ, (∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ r ∧ ℓ ≠ a ∧ ℓ ≠ b) →
      ∃ x : ℕ, 0 < x ∧ x ≤ M ∧ ¬ r ∣ x ∧ Near a δ x ∧ Near b δ x := by
  have hlo : (min a b).Prime := by
    rcases min_choice a b with h | h <;> rw [h] <;> assumption
  have hhi : (max a b).Prime := by
    rcases max_choice a b with h | h <;> rw [h] <;> assumption
  have hlt : min a b < max a b := min_lt_max.mpr hab
  have dense : ∀ s : ℕ, s.Prime → max a b < s → DiagDense ![a, b, s] := by
    intro s hs hsm
    have h2 : ∀ i : Fin 3, 2 ≤ ![min a b, max a b, s] i := by
      intro i
      fin_cases i
      · exact hlo.two_le
      · exact hhi.two_le
      · exact hs.two_le
    have hco : ∀ i j : Fin 3, i ≠ j →
        Nat.Coprime (![min a b, max a b, s] i) (![min a b, max a b, s] j) := by
      have c01 : Nat.Coprime (min a b) (max a b) := (Nat.coprime_primes hlo hhi).mpr hlt.ne
      have c02 : Nat.Coprime (min a b) s := (Nat.coprime_primes hlo hs).mpr (hlt.trans hsm).ne
      have c12 : Nat.Coprime (max a b) s := (Nat.coprime_primes hhi hs).mpr hsm.ne
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd rfl hij
          | exact c01
          | exact c01.symm
          | exact c02
          | exact c02.symm
          | exact c12
          | exact c12.symm
    have hsorted : DiagDense ![min a b, max a b, s] :=
      dense_three _ h2 hlt hsm hco (H s hs hsm).1 (H s hs hsm).2.1 (H s hs hsm).2.2
    rcases le_total a b with h | h
    · rwa [min_eq_left h, max_eq_right h] at hsorted
    · rw [min_eq_right h, max_eq_left h] at hsorted
      have := diagDense_comp ![b, a, s] (Equiv.swap (0 : Fin 3) 1) hsorted
      have e : (![b, a, s] ∘ (Equiv.swap (0 : Fin 3) 1)) = ![a, b, s] := by
        funext i
        fin_cases i <;> rfl
      rwa [e] at this
  obtain ⟨s, hs1, hs⟩ := Nat.exists_infinite_primes (max a b + 1)
  obtain ⟨s', hs'1, hs'⟩ := Nat.exists_infinite_primes (s + 1)
  exact pair_uniform ha hb hs hs' (by omega) (dense s hs (by omega))
    (dense s' hs' (by omega)) δ hδ

end ThreePrimesCharactersM40
