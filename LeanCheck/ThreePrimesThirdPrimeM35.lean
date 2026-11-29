import LeanCheck.ThreePrimesEffMainM31

/-!
# ThreePrimesThirdPrimeM35: ball elements not divisible by a further modulus

* `avoidance`: if a family of integers `p i ≥ 2` has diagonal density and `r ≥ 2` is coprime to
  all of them, then for every `δ > 0` there is a positive `x`, not divisible by `r`, all of whose
  terms `x / p i ^ n ^ 2` are within `δ` of an integer.
* `three_bases_avoidance`: the same for three pairwise coprime bases, from
  `ThreePrimesMainM28.diagonal_density` and its three classical hypotheses.
* `pair_bound`: for three pairwise coprime bases and a chosen index `j`, such an `x` for the two
  other bases, not divisible by `p j`, with `x ≤ 1 + exp (C * (log 4) ^ κ)`, from
  `ThreePrimesEffMainM31.effective_density` and its hypotheses. The constants depend on `δ`;
  computability is not stated.
-/

namespace ThreePrimesThirdPrimeM35

open Real

/-- The distance from a real number to the nearest integer. -/
noncomputable def dist1 (x : ℝ) : ℝ := |x - round x|

lemma dist1_le (x : ℝ) (m : ℤ) : dist1 x ≤ |x - m| := round_le x m

lemma dist1_add (x y : ℝ) : dist1 (x + y) ≤ dist1 x + dist1 y := by
  refine le_trans (dist1_le _ (round x + round y)) ?_
  have h : x + y - ((round x + round y : ℤ) : ℝ) = (x - round x) + (y - round y) := by
    push_cast; ring
  rw [h]
  exact abs_add_le _ _

lemma dist1_natMul (r : ℕ) (x : ℝ) : dist1 ((r : ℝ) * x) ≤ r * dist1 x := by
  refine le_trans (dist1_le _ ((r : ℤ) * round x)) ?_
  have h : (r : ℝ) * x - (((r : ℤ) * round x : ℤ) : ℝ) = r * (x - round x) := by
    push_cast; ring
  rw [h, abs_mul, Nat.abs_cast]
  exact le_rfl

lemma dist1_neg_le (x : ℝ) : dist1 (-x) ≤ dist1 x := by
  refine le_trans (dist1_le _ (-round x)) ?_
  have h : -x - ((-round x : ℤ) : ℝ) = -(x - round x) := by push_cast; ring
  rw [h, abs_neg]
  exact le_rfl

lemma dist1_neg (x : ℝ) : dist1 (-x) = dist1 x := by
  refine le_antisymm (dist1_neg_le x) ?_
  have h := dist1_neg_le (-x)
  rwa [neg_neg] at h

lemma dist1_int (m : ℤ) : dist1 (m : ℝ) = 0 := by simp [dist1]

lemma dist1_natAbs (k : ℤ) (q : ℝ) :
    dist1 ((k.natAbs : ℝ) / q) = dist1 ((k : ℝ) / q) := by
  have h : (k.natAbs : ℝ) = |(k : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rcases le_or_gt 0 (k : ℝ) with hk | hk
  · rw [h, abs_of_nonneg hk]
  · rw [h, abs_of_neg hk, neg_div, dist1_neg]

/-- Diagonal density of the family `p`. -/
def DiagDense {ι : Type*} (p : ι → ℕ) : Prop :=
  ∀ (z : ι → ℤ) (ε : ℝ), 0 < ε → ∃ w : ℤ, ∀ i, ∀ n : ℕ,
    dist1 (((w - z i : ℤ) : ℝ) / (p i : ℝ) ^ (n ^ 2)) < ε

/-- Diagonal density gives ball elements not divisible by a coprime modulus. -/
theorem avoidance {ι : Type*} (p : ι → ℕ) (hp : ∀ i, 2 ≤ p i) (r : ℕ) (hr : 2 ≤ r)
    (hco : ∀ i, Nat.Coprime (p i) r) (hD : DiagDense p) (δ : ℝ) (hδ : 0 < δ) :
    ∃ x : ℕ, 0 < x ∧ ¬ r ∣ x ∧ ∀ i, ∀ n : ℕ, dist1 ((x : ℝ) / (p i : ℝ) ^ (n ^ 2)) < δ := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hδr : 0 < δ / (2 * r) := by positivity
  obtain ⟨A, hA⟩ := exists_pow_lt_of_lt_one hδr (by norm_num : (1 / 2 : ℝ) < 1)
  have hb : ∀ i, ∃ b z : ℕ, b < r ∧ b * p i ^ (A ^ 2) = 1 + r * z := by
    intro i
    have hc : Nat.Coprime (p i ^ (A ^ 2)) r := Nat.Coprime.pow_left _ (hco i)
    obtain ⟨m, hmr, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (by omega : 1 < r)
    have hmod : (m * p i ^ (A ^ 2)) % r = 1 := by
      rw [Nat.mul_comm]
      exact hm
    refine ⟨m, (m * p i ^ (A ^ 2)) / r, hmr, ?_⟩
    have h := Nat.mod_add_div (m * p i ^ (A ^ 2)) r
    rw [hmod] at h
    exact h.symm
  choose b z hbr hbz using hb
  obtain ⟨w, hw⟩ := hD (fun i => (z i : ℤ)) (δ / (2 * r)) hδr
  set K : ℤ := 1 + r * w with hK
  have hnd : ¬ (r : ℤ) ∣ K := by
    intro h
    have h1 : (r : ℤ) ∣ 1 := (Int.dvd_add_left (dvd_mul_right (r : ℤ) w)).mp h
    have h2 : r ∣ 1 := by exact_mod_cast h1
    have := Nat.le_of_dvd one_pos h2
    omega
  have hK0 : K ≠ 0 := by
    intro h
    exact hnd (h ▸ dvd_zero _)
  refine ⟨K.natAbs, Int.natAbs_pos.mpr hK0, ?_, ?_⟩
  · intro h
    exact hnd (Int.natCast_dvd.mpr h)
  intro i n
  rw [dist1_natAbs]
  have hp0 : (0 : ℝ) < p i := by exact_mod_cast lt_of_lt_of_le two_pos (hp i)
  set q : ℝ := (p i : ℝ) ^ (n ^ 2) with hq
  have hq0 : 0 < q := pow_pos hp0 _
  have hbzR : ((b i : ℝ) * (p i : ℝ) ^ (A ^ 2)) = 1 + r * (z i : ℝ) := by
    exact_mod_cast hbz i
  have hsplit : (K : ℝ) / q = ((b i : ℝ) * (p i : ℝ) ^ (A ^ 2)) / q
      + (r : ℝ) * (((w - (z i : ℤ) : ℤ) : ℝ) / q) := by
    rw [hbzR, hK]
    push_cast
    ring
  have hy : dist1 (((b i : ℝ) * (p i : ℝ) ^ (A ^ 2)) / q) < δ / 2 := by
    rcases le_or_gt n A with hn | hn
    · have hsq : n ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left hn 2
      have hint : ((b i : ℝ) * (p i : ℝ) ^ (A ^ 2)) / q
          = (((b i : ℤ) * (p i : ℤ) ^ (A ^ 2 - n ^ 2) : ℤ) : ℝ) := by
        rw [hq, div_eq_iff (ne_of_gt (pow_pos hp0 _))]
        push_cast
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hsq]
      rw [hint, dist1_int]
      positivity
    · have hsq : A ^ 2 + (2 * A + 1) ≤ n ^ 2 := by
        have : (A + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
        nlinarith
      have hfrac : (p i : ℝ) ^ (A ^ 2) / q ≤ (1 / 2 : ℝ) ^ A := by
        have h1 : (p i : ℝ) ^ (A ^ 2) / q ≤ (1 / (p i : ℝ)) ^ (2 * A + 1) := by
          rw [div_pow, one_pow, hq, div_le_div_iff₀ (pow_pos hp0 _) (pow_pos hp0 _), one_mul,
            ← pow_add]
          have h1p : (1 : ℝ) ≤ p i := by exact_mod_cast le_trans one_le_two (hp i)
          exact pow_le_pow_right₀ h1p hsq
        have h2 : (1 / (p i : ℝ)) ^ (2 * A + 1) ≤ (1 / 2 : ℝ) ^ (2 * A + 1) := by
          have h2p : (2 : ℝ) ≤ p i := by exact_mod_cast hp i
          exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le two_pos h2p) _
        have h3 : (1 / 2 : ℝ) ^ (2 * A + 1) ≤ (1 / 2 : ℝ) ^ A :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        exact le_trans h1 (le_trans h2 h3)
      have hmul : ((b i : ℝ) * (p i : ℝ) ^ (A ^ 2)) / q
          = (b i : ℝ) * ((p i : ℝ) ^ (A ^ 2) / q) := by ring
      have hpos : 0 ≤ (p i : ℝ) ^ (A ^ 2) / q := le_of_lt (div_pos (pow_pos hp0 _) hq0)
      have hd0 : dist1 ((p i : ℝ) ^ (A ^ 2) / q) ≤ (p i : ℝ) ^ (A ^ 2) / q := by
        have h := dist1_le ((p i : ℝ) ^ (A ^ 2) / q) 0
        rwa [Int.cast_zero, sub_zero, abs_of_nonneg hpos] at h
      have hbr' : (b i : ℝ) ≤ r := by exact_mod_cast le_of_lt (hbr i)
      rw [hmul]
      calc dist1 ((b i : ℝ) * ((p i : ℝ) ^ (A ^ 2) / q))
          ≤ (b i : ℝ) * dist1 ((p i : ℝ) ^ (A ^ 2) / q) := dist1_natMul _ _
        _ ≤ (r : ℝ) * (1 / 2 : ℝ) ^ A :=
            mul_le_mul hbr' (le_trans hd0 hfrac) (abs_nonneg _) (le_of_lt hr0)
        _ < (r : ℝ) * (δ / (2 * r)) := mul_lt_mul_of_pos_left hA hr0
        _ = δ / 2 := by field_simp
  have hrest : dist1 ((r : ℝ) * (((w - (z i : ℤ) : ℤ) : ℝ) / q)) < δ / 2 := by
    calc dist1 ((r : ℝ) * (((w - (z i : ℤ) : ℤ) : ℝ) / q))
        ≤ (r : ℝ) * dist1 (((w - (z i : ℤ) : ℤ) : ℝ) / q) := dist1_natMul _ _
      _ < (r : ℝ) * (δ / (2 * r)) := mul_lt_mul_of_pos_left (hw i n) hr0
      _ = δ / 2 := by field_simp
  rw [hsplit]
  calc _ ≤ _ := dist1_add _ _
    _ < δ / 2 + δ / 2 := add_lt_add hy hrest
    _ = δ := by ring

/-- Three pairwise coprime bases: avoidance of any further coprime modulus. -/
theorem three_bases_avoidance (p : Fin 3 → ℕ) (hp : ∀ i, 2 ≤ p i) (h01 : p 0 < p 1)
    (h12 : p 1 < p 2) (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (hM : ThreePrimesMainM28.TwoLogForms p) (hS : ThreePrimesMainM28.TwoTermSeparation p)
    (hGS : ThreePrimesRaysM17.NotQuadratic (sqrt (log (p 0)) / sqrt (log (p 1))))
    (r : ℕ) (hr : 2 ≤ r) (hrco : ∀ i, Nat.Coprime (p i) r) (δ : ℝ) (hδ : 0 < δ) :
    ∃ x : ℕ, 0 < x ∧ ¬ r ∣ x ∧ ∀ i, ∀ n : ℕ, dist1 ((x : ℝ) / (p i : ℝ) ^ (n ^ 2)) < δ :=
  avoidance p hp r hr hrco
    (fun z ε hε => ThreePrimesMainM28.diagonal_density p hp h01 h12 hco hM hS hGS z ε hε) δ hδ

/-- Two of three pairwise coprime bases, the third as the avoided modulus, with a bound. -/
theorem pair_bound (p : Fin 3 → ℕ) (hp : ∀ i, 2 ≤ p i) (h01 : p 0 < p 1)
    (h12 : p 1 < p 2) (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (hM : ThreePrimesMainM28.TwoLogForms p) (hS : ThreePrimesMainM28.TwoTermSeparation p)
    (hQ : ThreePrimesEffMainM31.QuadForms p) (j : Fin 3) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∃ κ : ℕ, ∃ x : ℕ, 0 < x ∧ ¬ p j ∣ x ∧
      (∀ i, i ≠ j → ∀ n : ℕ, dist1 ((x : ℝ) / (p i : ℝ) ^ (n ^ 2)) < δ) ∧
      (x : ℝ) ≤ 1 + exp (C * (log 4) ^ κ) := by
  have hpj : (0 : ℝ) < p j := by exact_mod_cast lt_of_lt_of_le two_pos (hp j)
  set ε : ℝ := min δ (1 / (2 * p j)) with hεdef
  have hε : 0 < ε := lt_min hδ (by positivity)
  obtain ⟨C, κ, h⟩ :=
    ThreePrimesEffMainM31.effective_density p hp h01 h12 hco hM hS hQ ε hε
  set b : Fin 3 → ℤ := fun i => if i = j then 1 else 0 with hb
  obtain ⟨k, hk, hbound⟩ := h b
  have hbj : b j = 1 := by simp [hb]
  -- the term `n = 1` of the base `p j` forces `k ≡ 1`
  have hdvd : (p j : ℤ) ∣ k - 1 := by
    have h1 := hk j 1
    rw [hbj] at h1
    simp only [one_pow, pow_one] at h1
    set y : ℝ := ((k - 1 : ℤ) : ℝ) / (p j : ℝ) with hy
    set m : ℤ := round y with hm
    have h2 : |y - m| < 1 / (2 * p j) := lt_of_lt_of_le h1 (min_le_right _ _)
    have h3 : |((k - 1 - m * p j : ℤ) : ℝ)| < 1 := by
      have e : ((k - 1 - m * p j : ℤ) : ℝ) = (y - m) * p j := by
        rw [hy]; push_cast; field_simp
      rw [e, abs_mul, Nat.abs_cast]
      calc |y - m| * (p j : ℝ) < 1 / (2 * p j) * p j := mul_lt_mul_of_pos_right h2 hpj
        _ = 1 / 2 := by field_simp
        _ < 1 := by norm_num
    have h4 : k - 1 - m * p j = 0 := by
      have : |k - 1 - m * p j| < 1 := by exact_mod_cast h3
      exact Int.abs_lt_one_iff.mp this
    exact ⟨m, by rw [mul_comm]; omega⟩
  have hnd : ¬ (p j : ℤ) ∣ k := by
    intro hk'
    have h1 : (p j : ℤ) ∣ 1 := by
      have := Int.dvd_sub hk' hdvd
      simpa using this
    have h2 : p j ∣ 1 := by exact_mod_cast h1
    have h3 := Nat.le_of_dvd one_pos h2
    have := hp j
    omega
  have hk0 : k ≠ 0 := by
    intro h0
    exact hnd (h0 ▸ dvd_zero _)
  refine ⟨|C|, κ, k.natAbs, Int.natAbs_pos.mpr hk0, ?_, ?_, ?_⟩
  · intro hx
    exact hnd (Int.natCast_dvd.mpr hx)
  · intro i hi n
    rw [dist1_natAbs]
    have hbi : b i = 0 := by simp [hb, hi]
    have h1 := hk i n
    rw [hbi, sub_zero] at h1
    exact lt_of_lt_of_le h1 (min_le_left _ _)
  · have hb0 : |(b 0 : ℝ)| ≤ 1 := by
      simp only [hb]; split_ifs <;> norm_num
    have hsum : |((b 1 - b 0 : ℤ) : ℝ)| + |((b 2 - b 0 : ℤ) : ℝ)| ≤ 2 := by
      have key : ∀ j : Fin 3,
          |((if (1 : Fin 3) = j then (1 : ℤ) else 0) - (if (0 : Fin 3) = j then 1 else 0))|
          + |((if (2 : Fin 3) = j then (1 : ℤ) else 0) - (if (0 : Fin 3) = j then 1 else 0))|
          ≤ 2 := by decide
      have := key j
      simp only [hb]
      exact_mod_cast this
    set L : ℝ := log (2 + |((b 1 - b 0 : ℤ) : ℝ)| + |((b 2 - b 0 : ℤ) : ℝ)|) with hL
    have hL0 : 0 ≤ L := by
      refine log_nonneg ?_
      have := abs_nonneg ((b 1 - b 0 : ℤ) : ℝ)
      have := abs_nonneg ((b 2 - b 0 : ℤ) : ℝ)
      linarith
    have hL4 : L ≤ log 4 := by
      refine log_le_log ?_ (by linarith)
      have := abs_nonneg ((b 1 - b 0 : ℤ) : ℝ)
      have := abs_nonneg ((b 2 - b 0 : ℤ) : ℝ)
      linarith
    have hexp : exp (C * L ^ κ) ≤ exp (|C| * (log 4) ^ κ) := by
      refine exp_le_exp.mpr ?_
      calc C * L ^ κ ≤ |C| * L ^ κ := mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hL0 _)
        _ ≤ |C| * (log 4) ^ κ :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hL4 _) (abs_nonneg _)
    have hx : (k.natAbs : ℝ) = |(k : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    have htri : |(k : ℝ)| ≤ |((k - b 0 : ℤ) : ℝ)| + |(b 0 : ℝ)| := by
      have e : (k : ℝ) = ((k - b 0 : ℤ) : ℝ) + (b 0 : ℝ) := by push_cast; ring
      calc |(k : ℝ)| = |((k - b 0 : ℤ) : ℝ) + (b 0 : ℝ)| := by rw [← e]
        _ ≤ _ := abs_add_le _ _
    rw [hx]
    linarith [le_trans hbound hexp]

end ThreePrimesThirdPrimeM35
