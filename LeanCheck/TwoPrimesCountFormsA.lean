import LeanCheck.TwoPrimesCountBase

/-!
# TwoPrimes: the forms in the case where the difference lies in the span of the `u`
-/

namespace TwoPrimesFlag

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

variable {s h : ℕ}

/-- The numbers whose sizes are used in the first case. -/
def qiA {h' : ℕ} (tt : Fin h' → Fin h) (m : Fin h') (is i0 : Fin s) : Fin h' → Idx s h :=
  fun t => if t = m then Sum.inr (is, i0) else Sum.inl (Sum.inr (tt t))

/-- The forms at infinity in the first case. -/
def LinfA {h' : ℕ} (a : Fin h' → ℚ) (m : Fin h') : Fin h' → Fin h' → ℚ :=
  fun t => if t = m then a else Pi.single t 1

/-- The recorded sizes are admissible in the first case. -/
def goodA {h' : ℕ} (κ : Idx s h → Option ℕ → Option ℤ) (μ C9 ρ : ℝ) (S : Finset ℕ)
    (tt : Fin h' → Fin h) (m : Fin h') (is i0 : Fin s) : Prop :=
  (∀ t, |kv κ μ (qiA tt m is i0 t) none| ≤ C9 + 1) ∧
    (∀ r ∈ S, ∀ t, |kv κ μ (Sum.inl (Sum.inr (tt t))) (some r)| ≤ C9 + 1) ∧
    ∑ t, kv κ μ (qiA tt m is i0 t) none
        + ∑ r ∈ S, ∑ t, kv κ μ (Sum.inl (Sum.inr (tt t))) (some r) ≤ -(ρ / 2)

lemma formsA {h' : ℕ} (a : Fin h' → ℚ) (m : Fin h') (hm : a m ≠ 0) (B' : ℕ) (hB1 : 1 ≤ B')
    (ha : ∀ t, Small B' (a t)) :
    LinearIndependent ℚ (LinfA a m) ∧
      LinearIndependent ℚ (fun t : Fin h' => (Pi.single t (1 : ℚ) : Fin h' → ℚ)) ∧
      (∀ t j, Small B' (LinfA a m t j)) ∧
      (∀ t j : Fin h', Small B' ((Pi.single t (1 : ℚ) : Fin h' → ℚ) j)) := by
  classical
  have hLp_li : LinearIndependent ℚ fun t : Fin h' => (Pi.single t (1 : ℚ) : Fin h' → ℚ) := by
    have h1 := (Pi.basisFun ℚ (Fin h')).linearIndependent
    have e1 : ⇑(Pi.basisFun ℚ (Fin h')) = fun t => Pi.single t 1 := by
      funext t; rw [Pi.basisFun_apply]
    rwa [e1] at h1
  have hLinf_li : LinearIndependent ℚ (LinfA a m) := by
    rw [Fintype.linearIndependent_iff]
    intro y hy
    have hcoord : ∀ j, ∑ t, y t * LinfA a m t j = 0 := by
      intro j
      have := congrFun hy j
      rwa [Finset.sum_apply] at this
    have hym : y m = 0 := by
      have h1 := hcoord m
      rw [sum_eq_single m] at h1
      · simp only [LinfA, if_pos] at h1
        exact (mul_eq_zero.1 h1).resolve_right hm
      · intro t _ ht
        simp only [LinfA, if_neg ht]
        rw [Pi.single_eq_of_ne (Ne.symm ht), mul_zero]
      · intro h; exact absurd (mem_univ m) h
    intro j
    by_cases hj : j = m
    · rw [hj]; exact hym
    have h1 := hcoord j
    rw [sum_eq_single j] at h1
    · simp only [LinfA, if_neg hj, Pi.single_eq_same, mul_one] at h1
      exact h1
    · intro t _ ht
      by_cases htm : t = m
      · rw [htm, hym, zero_mul]
      · simp only [LinfA, if_neg htm]
        rw [Pi.single_eq_of_ne (Ne.symm ht), mul_zero]
    · intro h; exact absurd (mem_univ j) h
  have hsmall1 : ∀ t j : Fin h', Small B' ((Pi.single t (1 : ℚ) : Fin h' → ℚ) j) := by
    intro t j
    have h1 : (Pi.single t (1 : ℚ) : Fin h' → ℚ) j = ((if j = t then 1 else 0 : ℤ) : ℚ) := by
      rw [Pi.single_apply]
      split_ifs <;> simp
    rw [h1]
    refine small_int _ hB1 _ ?_
    have h2 : (1 : ℤ) ≤ (B' : ℤ) := by exact_mod_cast hB1
    split_ifs
    · rw [abs_one]; exact h2
    · rw [abs_zero]; exact zero_le_one.trans h2
  refine ⟨hLinf_li, hLp_li, fun t j => ?_, hsmall1⟩
  simp only [LinfA]
  split_ifs
  · exact ha j
  · exact hsmall1 t j

lemma valsA {l : Fin s → ℕ} {L : ℕ} (hL : L ≠ 0) {P C2 lc R δ0 ρ μ C9 Y : ℝ} {S : Finset ℕ}
    {bs : Fin h → Fin s} {θ : Fin h → ℚ} {i0 : Fin s} {κ : Idx s h → Option ℕ → Option ℤ}
    (is : Fin s) (his : κ (Sum.inr (is, i0)) none ≠ none) {h' : ℕ} (tt : Fin h' → Fin h)
    (a : Fin h' → ℚ) (m : Fin h') (H : Point l L P C2 lc R δ0 ρ bs θ i0 Y)
    (ht : HasType S bs θ μ C9 Y κ H.v)
    (haw : Fd κ bs θ is i0 (fun j => (H.v j : ℚ))
      = ∑ t, a t * ((H.v (Fin.natAdd s (tt t)) : ℤ) : ℚ)) :
    (∀ t, ev (LinfA a m t) (fun u => H.v (Fin.natAdd s (tt u)))
        = qform bs θ (qiA tt m is i0 t) (fun j => (H.v j : ℚ))) ∧
      (∀ t, ev (Pi.single t 1) (fun u => H.v (Fin.natAdd s (tt u)))
        = qform bs θ (Sum.inl (Sum.inr (tt t))) (fun j => (H.v j : ℚ))) ∧
      (∀ t, qform bs θ (qiA tt m is i0 t) (fun j => (H.v j : ℚ)) ≠ 0) ∧
      (∀ t, qform bs θ (Sum.inl (Sum.inr (tt t))) (fun j => (H.v j : ℚ)) ≠ 0) := by
  classical
  have hsingle : ∀ t : Fin h', ev (Pi.single t 1) (fun u => H.v (Fin.natAdd s (tt u)))
      = (H.v (Fin.natAdd s (tt t)) : ℚ) := by
    intro t
    unfold ev
    rw [sum_eq_single t]
    · rw [Pi.single_eq_same, one_mul]
    · intro u _ hu
      rw [Pi.single_eq_of_ne hu, zero_mul]
    · intro h; exact absurd (mem_univ t) h
  have hyne : ∀ t : Fin h', (H.v (Fin.natAdd s (tt t)) : ℚ) ≠ 0 := by
    intro t
    rw [H.hy (tt t)]
    exact_mod_cast mul_ne_zero hL (H.hqu0 (tt t))
  have hFm : ev a (fun u => H.v (Fin.natAdd s (tt u)))
      = qform bs θ (Sum.inr (is, i0)) (fun j => (H.v j : ℚ)) := by
    rw [← Fd_val is i0 ht, haw]
    rfl
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · by_cases htm : t = m
    · simp only [LinfA, qiA, if_pos htm]
      exact hFm
    · simp only [LinfA, qiA, if_neg htm]
      rw [hsingle]
      rfl
  · rw [hsingle]
    rfl
  · by_cases htm : t = m
    · simp only [qiA, if_pos htm]
      exact type_ne_zero ht _ his
    · simp only [qiA, if_neg htm]
      exact hyne t
  · exact hyne t

end TwoPrimesFlag
