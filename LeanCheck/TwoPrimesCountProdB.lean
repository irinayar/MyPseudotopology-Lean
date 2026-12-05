import LeanCheck.TwoPrimesCountBase

/-!
# TwoPrimes: the product bound when there are several classes
-/

namespace TwoPrimesFlag

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

/-- The numbers whose sizes are used at the place at infinity. -/
def qiB {s h h' k : ℕ} (tt : Fin h' → Fin h) (ig : Fin k → Fin s) (t0 : Fin k) :
    Fin (h' + k) → Idx s h :=
  Fin.append (fun a => Sum.inl (Sum.inr (tt a)))
    (fun t => if t = t0 then Sum.inl (Sum.inl (ig t0)) else Sum.inr (ig t, ig t0))

/-- The numbers whose sizes are used at the primes. -/
def qpB {s h h' k : ℕ} (tt : Fin h' → Fin h) (ir : ℕ → Fin k → Fin s) (r : ℕ) :
    Fin (h' + k) → Idx s h :=
  Fin.append (fun a => Sum.inl (Sum.inr (tt a))) (fun t => Sum.inl (Sum.inl (ir r t)))

set_option maxHeartbeats 4000000 in
-- the product of the sizes at a point
lemma prodB {s h h' k : ℕ} {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) {L : ℕ} (hL : L ≠ 0)
    {P C2 lc R δ0 ρ Y : ℝ} (hP0 : 0 ≤ P) (hC20 : 0 < C2) (hlcAll : lamAll l = lc)
    {bs : Fin h → Fin s} {θ : Fin h → ℚ} {i0 : Fin s}
    (H : Point l L P C2 lc R δ0 ρ bs θ i0 Y) (T : ℝ) (hT1 : 1 ≤ T) (hT2 : T ≤ 2) (hTR : T < R)
    (hTb : ∀ (k : ℕ), 2 ≤ k → ∀ f : Fin s → Fin k, Function.Surjective f →
      (∑ t, lamB l f t) - lamAll l ≤ ((k : ℝ) - 1) * T)
    (hδ0pos : 0 < δ0) (hδ1' : δ0 ≤ (R - T) / 4) (hρ0 : 0 < ρ) (hY' : 0 < Y) (hk2 : 2 ≤ k)
    (tt : Fin h' → Fin h) (lev : Fin s → Fin k) (ig : Fin k → Fin s) (hig : ∀ t, lev (ig t) = t)
    (t0 : Fin k) (ir : ℕ → Fin k → Fin s)
    (hblock : ∀ t : Fin k, (univ.filter fun j => lev j = t).Nonempty)
    (hirmin : ∀ r t, expoF l _ (hblock t) r
      = ((l (ir r t)).factorization r : ℝ) / log (l (ir r t))) :
    (∏ a, nrm none (qform bs θ (qiB tt ig t0 a) (fun j => (H.v j : ℚ))))
        * ∏ r ∈ primes l, ∏ a, nrm (some r) (qform bs θ (qpB tt ir r a) (fun j => (H.v j : ℚ)))
      ≤ ((L : ℝ) ^ h' * ((L : ℝ) ^ k * C2 * (2 * P) ^ (k - 1)) + 1)
        * exp (-((R - T) / 4 * Y)) := by
  classical
  set δ1 : ℝ := (R - T) / 4 with hδ1def
  have hδ1 : δ0 ≤ δ1 := hδ1'
  have hδ10 : 0 < δ1 := lt_of_lt_of_le hδ0pos hδ1
  have hLR : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hk1 : 1 ≤ k := by omega
  set x : Fin s → ℤ := fun i => H.v (Fin.castAdd h i) with hx
  set y : Fin h → ℤ := fun t => H.v (Fin.natAdd s t) with hy
  set φinf : Fin k → (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ := fun t =>
    if t = t0 then pfF s h (ig t0) else FlF bs θ (ig t) (ig t0) with hφinf
  set zt : Fin k → ℝ := fun t => |((φinf t (fun j => (H.v j : ℚ)) : ℚ) : ℝ)| with hzt
  set c1w : ℝ := H.c1 + ρ * Y with hc1w
  have hxv : ∀ i, pfF s h i (fun j => (H.v j : ℚ)) = (x i : ℚ) := fun i => rfl
  have hyv : ∀ t, pgF s h t (fun j => (H.v j : ℚ)) = (y t : ℚ) := fun t => rfl
  have hyR : ∀ t, (y t : ℝ) = ((L * H.qu t : ℕ) : ℝ) := fun t => by
    have e1 : y t = ((L * H.qu t : ℕ) : ℤ) := H.hy t
    rw [e1, Int.cast_natCast]
  have hy0 : ∀ t, (0 : ℝ) ≤ y t := fun t => by rw [hyR]; exact Nat.cast_nonneg _
  have hinfprod : (∏ a, nrm none (qform bs θ (qiB tt ig t0 a) (fun j => (H.v j : ℚ))))
      = (∏ a, ((L * H.qu (tt a) : ℕ) : ℝ)) * ∏ t, zt t := by
    rw [Fin.prod_univ_add]
    congr 1
    · refine prod_congr rfl fun a _ => ?_
      simp only [qiB, Fin.append_left, nrm]
      change |((pgF s h (tt a) (fun j => (H.v j : ℚ)) : ℚ) : ℝ)| = _
      rw [hyv, Rat.cast_intCast, abs_of_nonneg (hy0 _), hyR]
    · refine prod_congr rfl fun t _ => ?_
      simp only [qiB, Fin.append_right, nrm, hzt, hφinf]
      split_ifs <;> rfl
  have hpprod : ∀ r, (∏ a, nrm (some r) (qform bs θ (qpB tt ir r a) (fun j => (H.v j : ℚ))))
      = (∏ a, (padicNorm r ((L * H.qu (tt a) : ℕ) : ℚ) : ℝ))
        * ∏ t, (padicNorm r (x (ir r t) : ℚ) : ℝ) := by
    intro r
    rw [Fin.prod_univ_add]
    congr 1
    · refine prod_congr rfl fun a _ => ?_
      simp only [qpB, Fin.append_left, nrm]
      change (padicNorm r (pgF s h (tt a) (fun j => (H.v j : ℚ))) : ℝ) = _
      rw [hyv]
      have e1 : y (tt a) = ((L * H.qu (tt a) : ℕ) : ℤ) := H.hy (tt a)
      rw [e1, Int.cast_natCast]
    · refine prod_congr rfl fun t _ => ?_
      simp only [qpB, Fin.append_right, nrm]
      change (padicNorm r (pfF s h (ir r t) (fun j => (H.v j : ℚ))) : ℝ) = _
      rw [hxv]
  have hpb := product_bound l hl L H.D H.hD0 H.hDsupp P hP0 H.c0 c1w H.m0 H.hdvd0 H.hm0
    H.γ x H.zg H.hx C2 lc hC20 H.hγb H.hxq (fun a => H.qu (tt a)) (fun a => H.hqu0 _)
    (fun a => H.hqusupp _) lev hblock ir (fun r t => hirmin r t) hk1 t0 (ig t0) zt
    (fun _ => abs_nonneg _)
    (by
      simp only [hzt, hφinf, if_pos]
      rw [hxv, Rat.cast_intCast])
    (by
      intro t htne
      simp only [hzt, hφinf, if_neg htne]
      exact H.hF (ig t) (ig t0))
  set Kf : ℝ := (L : ℝ) ^ h' * ((L : ℝ) ^ k * C2 * (2 * P) ^ (k - 1)) with hKf
  have hKf0 : 0 ≤ Kf := mul_nonneg (pow_nonneg hLR.le _)
    (mul_nonneg (mul_nonneg (pow_nonneg hLR.le _) hC20.le) (pow_nonneg (by linarith) _))
  have hexpo : (∑ t, lamB l lev t - lc) * H.c0 - ((k : ℝ) - 1) * c1w ≤ -(δ1 * Y) := by
    have h1 := hTb k hk2 lev (fun t => ⟨ig t, hig t⟩)
    rw [hlcAll] at h1
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hwY : 0 ≤ ρ * Y := mul_nonneg hρ0.le hY'.le
    have h2 := mul_le_mul_of_nonneg_right h1 H.hc00
    have h3 : T * H.c0 ≤ T * ((1 + δ0) * Y) :=
      mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right hwY) H.hc0u) (by linarith)
    have h4 : (R - δ0) * Y ≤ c1w := le_trans H.hc1l (le_add_of_nonneg_right hwY)
    have h5 : T * ((1 + δ0) * Y) - (R - δ0) * Y ≤ -(δ1 * Y) := by
      have h6 : δ0 * (T + 1) ≤ 3 * δ1 := by
        have h7 : δ0 * (T + 1) ≤ δ0 * 3 := mul_le_mul_of_nonneg_left (by linarith) hδ0pos.le
        have h8 : δ0 ≤ δ1 := hδ1
        linarith
      have h9 : T - R + δ0 * (T + 1) ≤ -δ1 := by
        have : R - T = 4 * δ1 := by rw [hδ1def]; ring
        linarith
      have h10 := mul_le_mul_of_nonneg_right h9 hY'.le
      have e1 : T * ((1 + δ0) * Y) - (R - δ0) * Y = (T - R + δ0 * (T + 1)) * Y := by ring
      rw [e1]
      linarith
    have h11 : T * H.c0 - c1w ≤ -(δ1 * Y) := by linarith
    have h12 : ((k : ℝ) - 1) * (T * H.c0 - c1w) ≤ ((k : ℝ) - 1) * -(δ1 * Y) :=
      mul_le_mul_of_nonneg_left h11 (by linarith)
    have h13 : ((k : ℝ) - 1) * -(δ1 * Y) ≤ -(δ1 * Y) := by
      have h14 : 0 ≤ δ1 * Y := mul_nonneg hδ10.le hY'.le
      have h15 := le_mul_of_one_le_left h14 (show (1 : ℝ) ≤ (k : ℝ) - 1 by linarith only [hkR])
      rw [mul_neg]
      exact neg_le_neg h15
    have e1 : ((k : ℝ) - 1) * T * H.c0 - ((k : ℝ) - 1) * c1w
        = ((k : ℝ) - 1) * (T * H.c0 - c1w) := by ring
    linarith
  rw [hinfprod, prod_congr rfl (fun r (_ : r ∈ primes l) => hpprod r)]
  refine hpb.trans ?_
  exact mul_le_mul (by linarith) (exp_le_exp.2 hexpo) (exp_pos _).le (by linarith)

end TwoPrimesFlag
