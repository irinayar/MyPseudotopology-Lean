import LeanCheck.TwoPrimesBeyondGolden

/-!
# TwoPrimes: an effective ratio below two for three pairwise coprime bases

If none of three pairwise coprime bases has a mark with position in `(Y, R Y]`, `R` close to `2`, then the
three approximants give a two variable equation in `S`-units with small coefficients, which a height bound for
such equations forbids.  That bound is a **hypothesis**:

* `UnitBound S C`: the theorem of Gyory and Yu on `a x + b y = 1` in `S`-units over the rationals.
-/

namespace TwoPrimesThreeRatio

open Finset Real TwoPrimesDigits TwoPrimesBeyondGolden

/-- A non-zero rational number whose numerator and denominator have no prime outside `S`. -/
def SUnit (S : Finset ℕ) (x : ℚ) : Prop :=
  x ≠ 0 ∧ ∀ p : ℕ, p.Prime → (p ∣ x.num.natAbs ∨ p ∣ x.den) → p ∈ S

/-- The height bound for the solutions of `a x + b y = 1` in `S`-units, with the constant `C`. -/
def UnitBound (S : Finset ℕ) (C : ℝ) : Prop :=
  ∀ a b x y : ℚ, a ≠ 0 → b ≠ 0 → SUnit S x → SUnit S y → a * x + b * y = 1 →
    max (height x) (height y) < C * max (max (height a) (height b)) 1

lemma height_quot_le {N M : ℤ} (hN : N ≠ 0) (hM : M ≠ 0) {H : ℝ} (hNH : |(N : ℝ)| ≤ exp H)
    (hMH : |(M : ℝ)| ≤ exp H) : height ((N : ℚ) / M) ≤ H := by
  unfold height
  set q : ℚ := (N : ℚ) / M with hq
  have h1 : q.num.natAbs ≤ N.natAbs := by
    have : q.num ∣ N := by rw [hq, ← Rat.divInt_eq_div]; exact Rat.num_dvd _ hM
    exact Nat.le_of_dvd (Int.natAbs_pos.2 hN) (Int.natAbs_dvd_natAbs.2 this)
  have h3 : q.den ≤ M.natAbs := by
    have : (q.den : ℤ) ∣ M := by rw [hq, ← Rat.divInt_eq_div]; exact Rat.den_dvd _ M
    exact Nat.le_of_dvd (Int.natAbs_pos.2 hM) (Int.natCast_dvd.1 this)
  have h4 : max q.num.natAbs q.den ≤ max N.natAbs M.natAbs := max_le_max h1 h3
  have h5 : 0 < max q.num.natAbs q.den := lt_of_lt_of_le q.den_pos (le_max_right _ _)
  have hcast : ∀ K : ℤ, ((K.natAbs : ℕ) : ℝ) = |(K : ℝ)| := fun K => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h6 : ((max N.natAbs M.natAbs : ℕ) : ℝ) ≤ exp H := by
    rw [Nat.cast_max, hcast, hcast]
    exact max_le hNH hMH
  have h7 : ((max q.num.natAbs q.den : ℕ) : ℝ) ≤ exp H := le_trans (by exact_mod_cast h4) h6
  have h8 := log_le_log (by exact_mod_cast h5) h7
  rwa [log_exp] at h8

/-- The quotient of coprime natural numbers: its parts and its height. -/
lemma coprime_quot {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (h : Nat.Coprime u v) (S : Finset ℕ)
    (hS : ∀ p : ℕ, p.Prime → p ∣ u ∨ p ∣ v → p ∈ S) :
    SUnit S ((u : ℚ) / v) ∧ height ((u : ℚ) / v) = log (max u v : ℕ) := by
  have hnum : ((u : ℚ) / v).num = (u : ℤ) := by
    have := Rat.num_div_eq_of_coprime (a := (u : ℤ)) (b := (v : ℤ)) (by exact_mod_cast hv)
      (by simpa using h)
    simpa using this
  have hden : ((u : ℚ) / v).den = v := by
    have := Rat.den_div_eq_of_coprime (a := (u : ℤ)) (b := (v : ℤ)) (by exact_mod_cast hv)
      (by simpa using h)
    have h2 : (((u : ℚ) / v).den : ℤ) = (v : ℤ) := by simpa using this
    exact_mod_cast h2
  refine ⟨⟨?_, fun p hp hd => ?_⟩, ?_⟩
  · exact div_ne_zero (by exact_mod_cast hu.ne') (by exact_mod_cast hv.ne')
  · rw [hnum, hden, Int.natAbs_natCast] at hd
    exact hS p hp hd
  · unfold height
    rw [hnum, hden, Int.natAbs_natCast]

set_option maxHeartbeats 800000 in
/-- **An effective ratio below two.**  One of three pairwise coprime bases has a mark with position in
`(Y, R Y]` with `R = 2 - 1 / (2 (C + 1))`. -/
theorem three_ratio (l : Fin 3 → ℕ) (hl : ∀ i, 2 ≤ l i)
    (hco : Pairwise fun a b => Nat.Coprime (l a) (l b)) (C : ℝ) (hC : 0 ≤ C)
    (hU : UnitBound (∏ i, l i).primeFactors C) (P : ℝ) (hP : ∀ i, (l i : ℝ) ≤ P)
    (ξ : ℝ) (α : Fin 3 → ℕ → ℚ) (hα : ∀ i, Approx (l i) ξ (α i)) (Y : ℝ)
    (hY : 2 * (C + 1) * log (2 * (∏ i, ((l i : ℝ) - 1)) * P) ≤ Y)
    (hdist : ∀ z : ℤ, exp (-Y) ≤ |ξ - z / ∏ i, ((l i : ℝ) - 1)|) :
    ∃ i j, IsMark (α i) j ∧ Y < (j : ℝ) * log (l i) ∧
      (j : ℝ) * log (l i) ≤ (2 - 1 / (2 * (C + 1))) * Y := by
  by_contra hcon
  push Not at hcon
  set G : ℝ := ∏ i, ((l i : ℝ) - 1) with hG
  set c0 : ℝ := log (2 * G * P) with hc0
  set ε : ℝ := 1 / (2 * (C + 1)) with hε
  set R : ℝ := 2 - ε with hR
  have hlR : ∀ i, (2 : ℝ) ≤ l i := fun i => by exact_mod_cast hl i
  have hP2 : 2 ≤ P := le_trans (hlR 0) (hP 0)
  have hG1 : 1 ≤ G := by
    rw [hG]
    refine prod_induction _ (fun x : ℝ => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl fun i _ => ?_
    have := hlR i
    linarith
  have hGP : P ≤ G * P := le_mul_of_one_le_left (by linarith) hG1
  have h4 : 4 ≤ 2 * G * P := by
    have : 2 * G * P = 2 * (G * P) := by ring
    linarith
  have hc01 : 1 < c0 := by
    have h1 : exp 1 < 4 := lt_trans exp_one_lt_d9 (by norm_num)
    have h2 := log_lt_log (exp_pos 1) (lt_of_lt_of_le h1 h4)
    rwa [log_exp] at h2
  have hexpc0 : exp c0 = 2 * G * P := by rw [hc0, exp_log (by linarith)]
  have hC1 : 0 < C + 1 := by linarith
  have hε0 : 0 < ε := by rw [hε]; exact div_pos one_pos (by linarith)
  have hεC : (C + 1) * ε = 1 / 2 := by rw [hε]; field_simp
  have hε2 : ε ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ C + 1 by linarith) hε0.le
    linarith
  have hY2 : 2 * c0 ≤ Y := by
    have h := mul_le_mul_of_nonneg_right (show 2 ≤ 2 * (C + 1) by linarith) (show 0 ≤ c0 by linarith)
    linarith
  have hY0 : 0 < Y := by linarith
  have hlog : ∀ i, 0 < log (l i) := fun i => log_pos (by have := hlR i; linarith)
  have hGqR : ((∏ i, ((l i : ℚ) - 1) : ℚ) : ℝ) = G := by
    simp only [hG, Rat.cast_prod, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one]
  -- the last mark of each base with position at most `Y`
  classical
  set k : Fin 3 → ℕ := fun i => Nat.findGreatest
    (fun j => (j = 0 ∨ IsMark (α i) j) ∧ (j : ℝ) * log (l i) ≤ Y) ⌊Y / log (l i)⌋₊ with hk
  have kspec : ∀ i, (k i : ℝ) * log (l i) ≤ Y := by
    intro i
    have h0 : (0 = 0 ∨ IsMark (α i) 0) ∧ ((0 : ℕ) : ℝ) * log (l i) ≤ Y :=
      ⟨Or.inl rfl, by rw [Nat.cast_zero, zero_mul]; exact hY0.le⟩
    exact (Nat.findGreatest_spec
      (P := fun j => (j = 0 ∨ IsMark (α i) j) ∧ (j : ℝ) * log (l i) ≤ Y) (Nat.zero_le _) h0).2
  have kmax : ∀ i j, IsMark (α i) j → (j : ℝ) * log (l i) ≤ Y → j ≤ k i := by
    intro i j hj hle
    refine Nat.le_findGreatest (Nat.le_floor ?_) ⟨Or.inr hj, hle⟩
    rw [le_div_iff₀ (hlog i)]
    exact hle
  have hclose : ∀ i, |ξ - (α i (k i) : ℝ)| ≤ P * exp (-(R * Y)) := by
    intro i
    set V : ℕ := ⌊exp (R * Y)⌋₊ + 1 with hV
    have hRY : 0 ≤ R * Y := mul_nonneg (by rw [hR]; linarith) hY0.le
    have h1 : 1 ≤ exp (R * Y) := one_le_exp hRY
    have hV2 : 2 ≤ V := by
      have : 1 ≤ ⌊exp (R * Y)⌋₊ := Nat.le_floor (by exact_mod_cast h1)
      omega
    have hVR : exp (R * Y) < (V : ℝ) := by
      rw [hV, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have h2 := close_of_no_mark (hl i) (hα i) (k := k i) hV2 (fun j hj hlt => by
      have h3 : l i ^ j ≤ ⌊exp (R * Y)⌋₊ := by omega
      have h4' : (l i : ℝ) ^ j ≤ exp (R * Y) := by
        have h5 : ((l i ^ j : ℕ) : ℝ) ≤ (⌊exp (R * Y)⌋₊ : ℝ) := by exact_mod_cast h3
        rw [Nat.cast_pow] at h5
        exact le_trans h5 (Nat.floor_le (exp_pos _).le)
      have h6 : (j : ℝ) * log (l i) ≤ R * Y := by
        have h7 := log_le_log (pow_pos (by have := hlR i; linarith) _) h4'
        rwa [log_pow, log_exp] at h7
      refine kmax i j hj ?_
      by_contra h
      exact absurd (hcon i j hj (not_le.1 h)) (not_lt.2 h6))
    refine le_trans h2 ?_
    rw [exp_neg, ← div_eq_mul_inv]
    exact div_le_div₀ (by linarith) (hP i) (exp_pos _) hVR.le
  -- the integer of a pair of bases
  have hsplit : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      G = ((l a : ℝ) - 1) * ((l b : ℝ) - 1) * ((l c : ℝ) - 1) ∧
      (∏ i, ((l i : ℚ) - 1)) = ((l a : ℚ) - 1) * ((l b : ℚ) - 1) * ((l c : ℚ) - 1) := by
    intro a b c hab hac hbc
    have huniv : (univ : Finset (Fin 3)) = {a, b, c} := by
      symm
      refine eq_univ_of_card _ ?_
      rw [card_insert_of_notMem (by simp [hab, hac]), card_insert_of_notMem (by simp [hbc]),
        card_singleton, Fintype.card_fin]
    constructor
    · rw [hG, huniv, prod_insert (by simp [hab, hac]), prod_insert (by simp [hbc]), prod_singleton]
      ring
    · rw [huniv, prod_insert (by simp [hab, hac]), prod_insert (by simp [hbc]), prod_singleton]
      ring
  have hl1q : ∀ i, (l i : ℚ) - 1 ≠ 0 := fun i h => by
    have : (2 : ℚ) ≤ l i := by exact_mod_cast hl i
    linarith
  have hpair : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ∃ N : ℤ,
      (N : ℚ) = (∏ i, ((l i : ℚ) - 1)) * (l a : ℚ) ^ k a * (l b : ℚ) ^ k b
        * (α a (k a) - α b (k b)) ∧ N ≠ 0 ∧ |(N : ℝ)| ≤ exp (ε * Y + c0) ∧
      (1 - ε) * Y - c0 ≤ (k a : ℝ) * log (l a) := by
    intro a b c hab hac hbc
    obtain ⟨hGr, hGq⟩ := hsplit a b c hab hac hbc
    obtain ⟨r, hr⟩ := (hα a).num (k a)
    obtain ⟨s, hs⟩ := (hα b).num (k b)
    obtain ⟨N0, hN0⟩ := anchor_int (hl a) (hl b) hr hs
    have hN : ((N0 * ((l c : ℤ) - 1) : ℤ) : ℚ) = (∏ i, ((l i : ℚ) - 1)) * (l a : ℚ) ^ k a
        * (l b : ℚ) ^ k b * (α a (k a) - α b (k b)) := by
      push_cast
      rw [hN0, hGq]
      ring
    set N : ℤ := N0 * ((l c : ℤ) - 1) with hNdef
    have hNne : N ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero] at hN
      have hne : (∏ i, ((l i : ℚ) - 1)) * (l a : ℚ) ^ k a * (l b : ℚ) ^ k b ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ ?_)) (pow_ne_zero _ ?_)
        · exact prod_ne_zero_iff.2 fun i _ => hl1q i
        · exact_mod_cast (show l a ≠ 0 by have := hl a; omega)
        · exact_mod_cast (show l b ≠ 0 by have := hl b; omega)
      have heq : α a (k a) = α b (k b) :=
        sub_eq_zero.1 ((mul_eq_zero.1 hN.symm).resolve_left hne)
      rw [← heq] at hs
      obtain ⟨y, hy⟩ := common_value (hl a) (hl b) (hco hab) hr hs
      have h2 : α a (k a) = ((y * ((l c : ℤ) - 1) : ℤ) : ℚ) / (∏ i, ((l i : ℚ) - 1)) := by
        rw [hy, hGq]
        push_cast
        rw [mul_div_mul_right _ _ (hl1q c)]
      have h3 : (α a (k a) : ℝ) = ((y * ((l c : ℤ) - 1) : ℤ) : ℝ) / G := by
        have h := congrArg (fun q : ℚ => (q : ℝ)) h2
        simp only [Rat.cast_div, Rat.cast_intCast] at h
        rw [h, hGqR]
      have h5 := hdist (y * ((l c : ℤ) - 1))
      rw [← h3] at h5
      have h6 := le_trans h5 (hclose a)
      have h7 : P * exp (-(R * Y)) < exp (-Y) := by
        have h8 : log P < (1 - ε) * Y := by
          have a1 : log P < c0 := by
            rw [hc0]
            refine log_lt_log (by linarith) ?_
            have : 2 * G * P = 2 * (G * P) := by ring
            linarith
          have a2 := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - ε by linarith) hY0.le
          linarith
        have h9 : P < exp ((1 - ε) * Y) := by
          have := exp_lt_exp.mpr h8
          rwa [exp_log (by linarith : (0 : ℝ) < P)] at this
        have e : exp (-Y) = exp ((1 - ε) * Y) * exp (-(R * Y)) := by
          rw [← exp_add]; congr 1; rw [hR]; ring
        rw [e]
        exact mul_lt_mul_of_pos_right h9 (exp_pos _)
      linarith
    have hpow : ∀ i, (l i : ℝ) ^ k i = exp ((k i : ℝ) * log (l i)) := fun i => by
      rw [← log_pow, exp_log (pow_pos (by have := hlR i; linarith) _)]
    have hsize : |(N : ℝ)| ≤ exp (c0 + (k a : ℝ) * log (l a) + (k b : ℝ) * log (l b) - R * Y) := by
      have e : (N : ℝ) = G * (l a : ℝ) ^ k a * (l b : ℝ) ^ k b
          * ((α a (k a) : ℝ) - (α b (k b) : ℝ)) := by
        have h := congrArg (fun q : ℚ => (q : ℝ)) hN
        simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast] at h
        rw [h, hGqR]
      have hd : |(α a (k a) : ℝ) - (α b (k b) : ℝ)| ≤ 2 * P * exp (-(R * Y)) := by
        have h3 := abs_sub_le (α a (k a) : ℝ) ξ (α b (k b) : ℝ)
        rw [abs_sub_comm (α a (k a) : ℝ) ξ] at h3
        have a1 := hclose a
        have a2 := hclose b
        linarith
      have h0 : 0 ≤ G * (l a : ℝ) ^ k a * (l b : ℝ) ^ k b := by
        have : (0 : ℝ) ≤ G := by linarith
        positivity
      rw [e, abs_mul, abs_of_nonneg h0]
      refine le_trans (mul_le_mul_of_nonneg_left hd h0) (le_of_eq ?_)
      rw [hpow a, hpow b, sub_eq_add_neg, exp_add, exp_add, exp_add, hexpc0]
      ring
    have hNR : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs hNne
    have hexp0 : 0 ≤ c0 + (k a : ℝ) * log (l a) + (k b : ℝ) * log (l b) - R * Y := by
      have h := log_le_log one_pos (le_trans hNR hsize)
      rwa [log_one, log_exp] at h
    have eR : R * Y = 2 * Y - ε * Y := by rw [hR]; ring
    refine ⟨N, hN, hNne, le_trans hsize (exp_le_exp.mpr ?_), ?_⟩
    · have a1 := kspec a
      have a2 := kspec b
      linarith
    · have a2 := kspec b
      have e1 : (1 - ε) * Y = Y - ε * Y := by ring
      linarith
  obtain ⟨N01, e01, n01, s01, y0⟩ := hpair 0 1 2 (by decide) (by decide) (by decide)
  obtain ⟨N12, e12, n12, s12, y1⟩ := hpair 1 2 0 (by decide) (by decide) (by decide)
  obtain ⟨N20, e20, n20, s20, y2⟩ := hpair 2 0 1 (by decide) (by decide) (by decide)
  have hid : (N01 : ℚ) * (l 2 : ℚ) ^ k 2 + (N12 : ℚ) * (l 0 : ℚ) ^ k 0
      + (N20 : ℚ) * (l 1 : ℚ) ^ k 1 = 0 := by
    rw [e01, e12, e20]
    ring
  have hlpos : ∀ i, 0 < l i ^ k i := fun i => pow_pos (by have := hl i; omega) _
  have hS : ∀ (i : Fin 3) (p : ℕ), p.Prime → p ∣ l i ^ k i → p ∈ (∏ i, l i).primeFactors := by
    intro i p hp hd
    refine Nat.mem_primeFactors.2 ⟨hp, ?_, ?_⟩
    · exact dvd_trans (hp.dvd_of_dvd_pow hd) (dvd_prod_of_mem l (mem_univ i))
    · exact prod_ne_zero_iff.2 fun i _ => by have := hl i; omega
  have hq : ∀ a b : Fin 3, a ≠ b →
      SUnit (∏ i, l i).primeFactors (((l a ^ k a : ℕ) : ℚ) / ((l b ^ k b : ℕ) : ℚ)) ∧
      height (((l a ^ k a : ℕ) : ℚ) / ((l b ^ k b : ℕ) : ℚ)) = log (max (l a ^ k a) (l b ^ k b) : ℕ) := by
    intro a b hab
    exact coprime_quot (hlpos a) (hlpos b) ((hco hab).pow _ _) _ fun p hp h =>
      h.elim (hS a p hp) (hS b p hp)
  set x : ℚ := ((l 2 ^ k 2 : ℕ) : ℚ) / ((l 1 ^ k 1 : ℕ) : ℚ) with hx
  set y : ℚ := ((l 0 ^ k 0 : ℕ) : ℚ) / ((l 1 ^ k 1 : ℕ) : ℚ) with hy
  set a : ℚ := ((-N01 : ℤ) : ℚ) / N20 with ha
  set b : ℚ := ((-N12 : ℤ) : ℚ) / N20 with hb
  have h20 : (N20 : ℚ) ≠ 0 := by exact_mod_cast n20
  have ha0 : a ≠ 0 := div_ne_zero (by exact_mod_cast neg_ne_zero.2 n01) h20
  have hb0 : b ≠ 0 := div_ne_zero (by exact_mod_cast neg_ne_zero.2 n12) h20
  have h1q : (l 1 : ℚ) ^ k 1 ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (show l 1 ≠ 0 by have := hl 1; omega))
  have heq : a * x + b * y = 1 := by
    rw [ha, hb, hx, hy]
    push_cast
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_eq_one_iff_eq (mul_ne_zero h20 h1q)]
    linear_combination -hid
  have habs : ∀ N : ℤ, |((-N : ℤ) : ℝ)| = |(N : ℝ)| := fun N => by rw [Int.cast_neg, abs_neg]
  have hha : height a ≤ ε * Y + c0 :=
    height_quot_le (neg_ne_zero.2 n01) n20 (by rw [habs]; exact s01) s20
  have hhb : height b ≤ ε * Y + c0 :=
    height_quot_le (neg_ne_zero.2 n12) n20 (by rw [habs]; exact s12) s20
  have hbound := hU a b x y ha0 hb0 (hq 2 1 (by decide)).1 (hq 0 1 (by decide)).1 heq
  have hH : max (max (height a) (height b)) 1 ≤ ε * Y + c0 := by
    refine max_le (max_le hha hhb) ?_
    have := mul_pos hε0 hY0
    linarith
  have hhx : (k 2 : ℝ) * log (l 2) ≤ height x := by
    rw [(hq 2 1 (by decide)).2]
    have h1 : ((l 2 ^ k 2 : ℕ) : ℝ) ≤ ((max (l 2 ^ k 2) (l 1 ^ k 1) : ℕ) : ℝ) := by
      exact_mod_cast le_max_left _ _
    have h2 := log_le_log (by exact_mod_cast hlpos 2) h1
    rwa [Nat.cast_pow, log_pow] at h2
  have hfin : (1 - ε) * Y - c0 < C * (ε * Y + c0) :=
    lt_of_le_of_lt (le_trans y2 (le_trans hhx (le_max_left _ _)))
      (lt_of_lt_of_le hbound (mul_le_mul_of_nonneg_left hH hC))
  have e : (1 - ε) * Y - c0 - C * (ε * Y + c0) = Y - ((C + 1) * ε) * Y - (C + 1) * c0 := by ring
  rw [hεC] at e
  have e2 : 2 * (C + 1) * c0 = 2 * ((C + 1) * c0) := by ring
  linarith

/-- The statement for the digits: a digit change, and a non-zero digit, with position in `(Y, R Y]`. -/
theorem three_ratio_digits (l : Fin 3 → ℕ) (hl : ∀ i, 2 ≤ l i)
    (hco : Pairwise fun a b => Nat.Coprime (l a) (l b)) (C : ℝ) (hC : 0 ≤ C)
    (hU : UnitBound (∏ i, l i).primeFactors C) (P : ℝ) (hP : ∀ i, (l i : ℝ) ≤ P)
    (ξ : ℝ) (Y : ℝ) (hY : 2 * (C + 1) * log (2 * (∏ i, ((l i : ℝ) - 1)) * P) ≤ Y)
    (hdist : ∀ z : ℤ, exp (-Y) ≤ |ξ - z / ∏ i, ((l i : ℝ) - 1)|) :
    (∃ (i : Fin 3) (k : ℕ), Y < (k : ℝ) * log (l i) ∧ (k : ℝ) * log (l i) ≤ (2 - 1 / (2 * (C + 1))) * Y ∧
      digit (l i) ξ k ≠ digit (l i) ξ (k + 1)) ∧
    (∃ (i : Fin 3) (k : ℕ), Y < (k : ℝ) * log (l i) ∧ (k : ℝ) * log (l i) ≤ (2 - 1 / (2 * (C + 1))) * Y ∧
      digit (l i) ξ k ≠ 0) := by
  constructor
  · obtain ⟨i, j, hj, h1, h2⟩ := three_ratio l hl hco C hC hU P hP ξ (fun i => alphaDC (l i) ξ)
      (fun i => approxDC (hl i) ξ) Y hY hdist
    refine ⟨i, j, h1, h2, fun h => hj.2 ?_⟩
    have h3 := alphaDC_sub (hl i) ξ hj.1
    rw [h, sub_self, Int.cast_zero, zero_div, sub_eq_zero] at h3
    exact h3
  · obtain ⟨i, j, hj, h1, h2⟩ := three_ratio l hl hco C hC hU P hP ξ (fun i => alphaNZ (l i) ξ)
      (fun i => approxNZ (hl i) ξ) Y hY hdist
    refine ⟨i, j, h1, h2, fun h => hj.2 ?_⟩
    have h3 := alphaNZ_sub (hl i) ξ hj.1
    rw [h, Int.cast_zero, zero_div, sub_eq_zero] at h3
    exact h3

end TwoPrimesThreeRatio
