import LeanCheck.TwoPrimesCountStep

/-!
# TwoPrimes: the step of the descent, with its sizes

A common denominator, integer equations for the forms, and the bound for the number of
intervals of one step.
-/

namespace TwoPrimesFlag

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

variable {s h : ℕ}

/-- The product of the numbers `l i - 1`, a common denominator of the `θ`. -/
def Lg (l : Fin s → ℕ) : ℕ := ∏ i, (l i - 1)

/-- Integer equations for `Lg` times one of the forms. -/
def qc (l : Fin s → ℕ) (bs : Fin h → Fin s) (e : Fin h → ℤ) : Idx s h → Fin (s + h) → ℤ
  | Sum.inl (Sum.inl i) => Fin.append (fun k => if k = i then (Lg l : ℤ) else 0) (fun _ => 0)
  | Sum.inl (Sum.inr t) => Fin.append (fun _ => 0) (fun u => if u = t then (Lg l : ℤ) else 0)
  | Sum.inr (i, j) => Fin.append
      (fun k => (if k = i then (Lg l : ℤ) else 0) - (if k = j then (Lg l : ℤ) else 0))
      (fun t => ((if bs t = i then 1 else 0) - (if bs t = j then 1 else 0))
        * (e t * ((Lg l / (l (bs t) - 1) : ℕ) : ℤ)))

/-- Integer equations for `Lg` times the difference of the sums of the terms. -/
def qcP (l : Fin s → ℕ) (bs : Fin h → Fin s) (e : Fin h → ℤ) (i j : Fin s) : Fin (s + h) → ℤ :=
  Fin.append (fun _ => 0)
    (fun t => ((if bs t = i then 1 else 0) - (if bs t = j then 1 else 0))
      * (e t * ((Lg l / (l (bs t) - 1) : ℕ) : ℤ)))

lemma Lg_pos {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) : 0 < Lg l :=
  prod_pos fun i _ => by have := hl i; omega

lemma Lg_theta {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) (i : Fin s) (e : ℤ) :
    (Lg l : ℚ) * ((e : ℚ) / ((l i : ℚ) - 1)) = ((e * ((Lg l / (l i - 1) : ℕ) : ℤ) : ℤ) : ℚ) := by
  have hd : l i - 1 ∣ Lg l := dvd_prod_of_mem (fun i => l i - 1) (mem_univ i)
  have h1 : ((l i - 1 : ℕ) : ℚ) = (l i : ℚ) - 1 := by
    have := hl i
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h2 : ((l i : ℚ) - 1) ≠ 0 := by
    rw [← h1]
    have := hl i
    exact_mod_cast (show l i - 1 ≠ 0 by omega)
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hd (by rw [h1]; exact h2), h1]
  field_simp

lemma pf_apply (i : Fin s) (w : Fin (s + h) → ℚ) : pfF s h i w = w (Fin.castAdd h i) := rfl

lemma pg_apply (t : Fin h) (w : Fin (s + h) → ℚ) : pgF s h t w = w (Fin.natAdd s t) := rfl

lemma pth_apply (bs : Fin h → Fin s) (θ : Fin h → ℚ) (i : Fin s) (w : Fin (s + h) → ℚ) :
    pthF bs θ i w = ∑ t, (if bs t = i then θ t * w (Fin.natAdd s t) else 0) := by
  simp only [pthF, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, pg_apply]
  rw [sum_filter]

lemma ite_sum_cast {n : ℕ} (i : Fin n) (c : ℤ) (w : Fin n → ℚ) :
    ∑ k, ((if k = i then c else 0 : ℤ) : ℚ) * w k = (c : ℚ) * w i := by
  rw [sum_eq_single i]
  · rw [if_pos rfl]
  · intro k _ hk
    rw [if_neg hk, Int.cast_zero, zero_mul]
  · intro hi; exact absurd (mem_univ i) hi

lemma qcP_spec {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) (bs : Fin h → Fin s) (e : Fin h → ℤ)
    (θ : Fin h → ℚ) (hθ : ∀ t, θ t = (e t : ℚ) / ((l (bs t) : ℚ) - 1)) (i j : Fin s)
    (w : Fin (s + h) → ℚ) :
    ∑ k, (qcP l bs e i j k : ℚ) * w k = (Lg l : ℚ) * ((pthF bs θ i - pthF bs θ j) w) := by
  rw [Fin.sum_univ_add]
  simp only [qcP, Fin.append_left, Fin.append_right, Int.cast_zero, zero_mul, sum_const_zero,
    zero_add]
  rw [LinearMap.sub_apply, pth_apply, pth_apply, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have h1 := Lg_theta hl (bs t) (e t)
  rw [← hθ t] at h1
  rw [Int.cast_mul, ← h1]
  split_ifs <;> push_cast <;> ring

lemma qc_spec {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) (bs : Fin h → Fin s) (e : Fin h → ℤ)
    (θ : Fin h → ℚ) (hθ : ∀ t, θ t = (e t : ℚ) / ((l (bs t) : ℚ) - 1)) (q : Idx s h)
    (w : Fin (s + h) → ℚ) :
    ∑ k, (qc l bs e q k : ℚ) * w k = (Lg l : ℚ) * (qform bs θ q w) := by
  rcases q with (i | t) | ⟨i, j⟩
  · rw [Fin.sum_univ_add]
    simp only [qc, Fin.append_left, Fin.append_right, Int.cast_zero, zero_mul, sum_const_zero,
      add_zero]
    rw [ite_sum_cast i (Lg l : ℤ) fun k => w (Fin.castAdd h k), Int.cast_natCast]
    rfl
  · rw [Fin.sum_univ_add]
    simp only [qc, Fin.append_left, Fin.append_right, Int.cast_zero, zero_mul, sum_const_zero,
      zero_add]
    rw [ite_sum_cast t (Lg l : ℤ) fun k => w (Fin.natAdd s k), Int.cast_natCast]
    rfl
  · have h1 := qcP_spec hl bs e θ hθ i j w
    have e1 : qform bs θ (Sum.inr (i, j)) w
        = w (Fin.castAdd h i) - w (Fin.castAdd h j) + (pthF bs θ i - pthF bs θ j) w := by
      change (FlF bs θ i j) w = _
      simp only [FlF, LinearMap.sub_apply, LinearMap.add_apply, pf_apply]
      ring
    rw [Fin.sum_univ_add] at h1 ⊢
    simp only [qcP, Fin.append_left, Fin.append_right, Int.cast_zero, zero_mul, sum_const_zero,
      zero_add] at h1
    simp only [qc, Fin.append_left, Fin.append_right]
    rw [h1, e1, mul_add]
    congr 1
    simp only [Int.cast_sub, sub_mul, sum_sub_distrib]
    rw [ite_sum_cast i (Lg l : ℤ) fun k => w (Fin.castAdd h k),
      ite_sum_cast j (Lg l : ℤ) fun k => w (Fin.castAdd h k), Int.cast_natCast]
    ring

lemma theta_entry {l : Fin s → ℕ} (bs : Fin h → Fin s) (e : Fin h → ℤ) (E : ℕ)
    (he : ∀ t, |e t| ≤ (E : ℤ)) (i j : Fin s) (t : Fin h) :
    |((if bs t = i then 1 else 0) - (if bs t = j then 1 else 0))
      * (e t * ((Lg l / (l (bs t) - 1) : ℕ) : ℤ))| ≤ (Lg l : ℤ) * (E : ℤ) := by
  have h1 : |((if bs t = i then (1 : ℤ) else 0) - (if bs t = j then 1 else 0))| ≤ 1 := by
    split_ifs <;> norm_num
  have h2 : |e t * ((Lg l / (l (bs t) - 1) : ℕ) : ℤ)| ≤ (Lg l : ℤ) * (E : ℤ) := by
    rw [abs_mul, Nat.abs_cast, mul_comm (Lg l : ℤ)]
    exact mul_le_mul (he t) (by exact_mod_cast Nat.div_le_self _ _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _)
  rw [abs_mul]
  exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma qcP_le {l : Fin s → ℕ} (bs : Fin h → Fin s) (e : Fin h → ℤ) (E : ℕ)
    (he : ∀ t, |e t| ≤ (E : ℤ)) (i j : Fin s) (k : Fin (s + h)) :
    |qcP l bs e i j k| ≤ (Lg l : ℤ) * ((E : ℤ) + 2) := by
  have h0 : (0 : ℤ) ≤ Lg l := Int.natCast_nonneg _
  refine Fin.addCases (fun a => ?_) (fun t => ?_) k
  · simp only [qcP, Fin.append_left, abs_zero]
    exact mul_nonneg h0 (by positivity)
  · simp only [qcP, Fin.append_right]
    exact (theta_entry bs e E he i j t).trans (mul_le_mul_of_nonneg_left (by omega) h0)

lemma qc_le {l : Fin s → ℕ} (bs : Fin h → Fin s) (e : Fin h → ℤ) (E : ℕ)
    (he : ∀ t, |e t| ≤ (E : ℤ)) (q : Idx s h) (k : Fin (s + h)) :
    |qc l bs e q k| ≤ (Lg l : ℤ) * ((E : ℤ) + 2) := by
  have h0 : (0 : ℤ) ≤ Lg l := Int.natCast_nonneg _
  have h2 : (Lg l : ℤ) * 1 ≤ (Lg l : ℤ) * ((E : ℤ) + 2) :=
    mul_le_mul_of_nonneg_left (by omega) h0
  rw [mul_one] at h2
  have h3 : (0 : ℤ) ≤ (Lg l : ℤ) * ((E : ℤ) + 2) := h0.trans h2
  have hite : ∀ (c : Prop) [Decidable c], |(if c then (Lg l : ℤ) else 0)|
      ≤ (Lg l : ℤ) * ((E : ℤ) + 2) := by
    intro c _
    split_ifs
    · rw [abs_of_nonneg h0]; exact h2
    · rw [abs_zero]; exact h3
  rcases q with (i | t) | ⟨i, j⟩
  · refine Fin.addCases (fun a => ?_) (fun u => ?_) k
    · simp only [qc, Fin.append_left]; exact hite _
    · simp only [qc, Fin.append_right, abs_zero]; exact h3
  · refine Fin.addCases (fun a => ?_) (fun u => ?_) k
    · simp only [qc, Fin.append_left, abs_zero]; exact h3
    · simp only [qc, Fin.append_right]; exact hite _
  · refine Fin.addCases (fun a => ?_) (fun u => ?_) k
    · simp only [qc, Fin.append_left]
      have h4 : |(if a = i then (Lg l : ℤ) else 0) - (if a = j then (Lg l : ℤ) else 0)|
          ≤ (Lg l : ℤ) * 2 := by
        rw [abs_le]
        constructor <;> split_ifs <;> omega
      exact h4.trans (mul_le_mul_of_nonneg_left (by omega) h0)
    · simp only [qc, Fin.append_right]
      exact (theta_entry bs e E he i j u).trans (mul_le_mul_of_nonneg_left (by omega) h0)

/-- The bound for the number of intervals of one step. -/
noncomputable def mmax (N p : ℕ) (δm : ℝ) : ℝ :=
  100000 * 2 ^ (2 * N) * (N : ℝ) ^ 10 / δm ^ 2 * log (3 * ((N : ℝ) * (p + 2)) / δm)

lemma mmax_mono (N p k : ℕ) (hk : 2 ≤ k) (hkN : k ≤ N) (δm δ : ℝ) (hm : 0 < δm) (hmd : δm ≤ δ)
    (hd1 : δ ≤ 1) :
    100000 * 2 ^ (2 * k) * (k : ℝ) ^ 10 / δ ^ 2 * log (3 * ((k : ℝ) * (p + 2)) / δ)
      ≤ mmax N p δm := by
  have hδ : 0 < δ := lt_of_lt_of_le hm hmd
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkNR : (k : ℝ) ≤ N := by exact_mod_cast hkN
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have harg : 1 ≤ 3 * ((k : ℝ) * (p + 2)) / δ := by
    rw [le_div_iff₀ hδ]
    have : (1 : ℝ) ≤ (k : ℝ) * (p + 2) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    linarith
  have hargle : 3 * ((k : ℝ) * (p + 2)) / δ ≤ 3 * ((N : ℝ) * (p + 2)) / δm := by
    refine div_le_div₀ ?_ ?_ hm hmd
    · exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkNR (by linarith)) (by norm_num)
  have hlog0 : 0 ≤ log (3 * ((k : ℝ) * (p + 2)) / δ) := log_nonneg harg
  have hlogle := log_le_log (lt_of_lt_of_le one_pos harg) hargle
  have h1 : (100000 : ℝ) * 2 ^ (2 * k) * (k : ℝ) ^ 10
      ≤ 100000 * 2 ^ (2 * N) * (N : ℝ) ^ 10 := by
    refine mul_le_mul ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) hkNR 10)
      (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
  have h2 : 100000 * 2 ^ (2 * k) * (k : ℝ) ^ 10 / δ ^ 2
      ≤ 100000 * 2 ^ (2 * N) * (N : ℝ) ^ 10 / δm ^ 2 :=
    div_le_div₀ (by positivity) h1 (pow_pos hm 2) (pow_le_pow_left₀ hm.le hmd 2)
  exact mul_le_mul h2 hlogle hlog0 (div_nonneg (by positivity) (pow_nonneg hm.le _))

/-- Independent functionals take arbitrary values. -/
lemma surj_of_indep {V : Type*} [AddCommGroup V] [Module ℚ V] {n : ℕ}
    (f : Fin n → Module.Dual ℚ V) (hf : LinearIndependent ℚ f) (c : Fin n → ℚ) :
    ∃ w : V, ∀ t, f t w = c t := by
  have hs : Function.Surjective (LinearMap.pi f) := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨g, hg0, hgk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    set y : Fin n → ℚ := fun t => g (Pi.single t 1) with hy
    have hgx : ∀ x : Fin n → ℚ, g x = ∑ t, x t * y t := by
      intro x
      have e : x = ∑ t, x t • (Pi.single t (1 : ℚ) : Fin n → ℚ) := by
        refine funext fun u => ?_
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [sum_ite_eq univ u]
        simp
      conv_lhs => rw [e]
      rw [map_sum]
      exact sum_congr rfl fun t _ => by rw [map_smul, smul_eq_mul]
    have h0 : ∑ t, y t • f t = 0 := by
      refine LinearMap.ext fun w => ?_
      have h1 : g (LinearMap.pi f w) = 0 := hgk (LinearMap.mem_range_self _ w)
      rw [hgx] at h1
      rw [LinearMap.sum_apply, LinearMap.zero_apply, ← h1]
      exact sum_congr rfl fun t _ => by
        rw [LinearMap.smul_apply, smul_eq_mul, LinearMap.pi_apply, mul_comm]
    have h2 := Fintype.linearIndependent_iff.1 hf y h0
    refine hg0 (LinearMap.ext fun x => ?_)
    rw [hgx, LinearMap.zero_apply]
    exact sum_eq_zero fun t _ => by rw [h2 t, mul_zero]
  obtain ⟨w, hw⟩ := hs c
  exact ⟨w, fun t => by rw [← hw, LinearMap.pi_apply]⟩

lemma small_int (B : ℕ) (hB : 1 ≤ B) (n : ℤ) (hn : |n| ≤ (B : ℤ)) : Small B (n : ℚ) :=
  ⟨n, 1, one_ne_zero, by rw [abs_one]; exact_mod_cast hB, hn, by rw [Int.cast_one, div_one]⟩

end TwoPrimesFlag
