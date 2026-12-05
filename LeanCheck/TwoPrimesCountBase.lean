import LeanCheck.TwoPrimesCountDescent

/-!
# TwoPrimes: the step of the descent

The constants of the step, the second form, and a basis of the solutions with its sizes.
-/

namespace TwoPrimesFlag

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

lemma sum_row {n N : ℕ} (f : Fin n → Fin N) (c : Fin n → ℤ) (w : Fin N → ℚ) :
    ∑ j, ((∑ t, if j = f t then c t else 0 : ℤ) : ℚ) * w j = ∑ t, (c t : ℚ) * w (f t) := by
  have h1 : ∀ j, ((∑ t, if j = f t then c t else 0 : ℤ) : ℚ) * w j
      = ∑ t, ((if j = f t then c t else 0 : ℤ) : ℚ) * w j := fun j => by
    rw [Int.cast_sum, sum_mul]
  rw [sum_congr rfl fun j _ => h1 j, sum_comm]
  exact sum_congr rfl fun t _ => ite_sum_cast (f t) (c t) w

lemma row_le {n N : ℕ} (f : Fin n → Fin N) (hf : Function.Injective f) (c : Fin n → ℤ) (M : ℤ)
    (hM : 0 ≤ M) (hc : ∀ t, |c t| ≤ M) (j : Fin N) :
    |∑ t, if j = f t then c t else 0| ≤ M := by
  by_cases h : ∃ t, j = f t
  · obtain ⟨t, rfl⟩ := h
    have e : (∑ u, if f t = f u then c u else 0) = c t := by
      rw [sum_eq_single t]
      · rw [if_pos rfl]
      · intro u _ hu
        have h2 : f t ≠ f u := fun h => hu (hf h).symm
        rw [if_neg h2]
      · intro h; exact absurd (mem_univ t) h
    rw [e]; exact hc t
  · have e : (∑ u, if j = f u then c u else 0) = 0 :=
      sum_eq_zero fun u _ => if_neg fun h' => h ⟨u, h'⟩
    rw [e, abs_zero]; exact hM

/-- Constants of the step. -/
noncomputable def Gexp (N : ℕ) : ℕ := 4 * (N + 1) ^ 2 * 16 ^ N

noncomputable def Thr (N p : ℕ) (ρ : ℝ) : ℝ :=
  200 * ((N : ℝ) + 1) ^ 5 * (((N : ℝ) + 1) * ((p : ℝ) + 3)) ^ N / ρ

noncomputable def dmin (N p : ℕ) (ρ C9 : ℝ) : ℝ := ρ / (8 * N * (2 * (C9 + 1) * ((p : ℝ) + 1)))

noncomputable def Omg (N p : ℕ) (ρ C9 : ℝ) : ℝ :=
  log (3 * ((N : ℝ) * ((p : ℝ) + 2))) / dmin N p ρ C9

/-- The difference of two sums of terms used in the step: the form `F_{is} - F_{i0}`, without the
`γ` when the type says that they all vanish. -/
noncomputable def Fd {s h : ℕ} (κ : Idx s h → Option ℕ → Option ℤ) (bs : Fin h → Fin s)
    (θ : Fin h → ℚ) (is i0 : Fin s) : (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ :=
  open Classical in
  if (∀ i : Fin s, κ (Sum.inl (Sum.inl i)) none = none) then pthF bs θ is - pthF bs θ i0
  else FlF bs θ is i0

lemma Fd_zero {s h : ℕ} {κ : Idx s h → Option ℕ → Option ℤ} (bs : Fin h → Fin s)
    (θ : Fin h → ℚ) (is i0 : Fin s) (h0 : ∀ i : Fin s, κ (Sum.inl (Sum.inl i)) none = none) :
    Fd κ bs θ is i0 = pthF bs θ is - pthF bs θ i0 := by
  unfold Fd
  exact if_pos h0

lemma Fd_ne {s h : ℕ} {κ : Idx s h → Option ℕ → Option ℤ} (bs : Fin h → Fin s)
    (θ : Fin h → ℚ) (is i0 : Fin s) (h0 : ¬∀ i : Fin s, κ (Sum.inl (Sum.inl i)) none = none) :
    Fd κ bs θ is i0 = FlF bs θ is i0 := by
  unfold Fd
  exact if_neg h0

/-- Integer equations for `Lg` times `Fd`. -/
noncomputable def qFd {s h : ℕ} (l : Fin s → ℕ) (κ : Idx s h → Option ℕ → Option ℤ)
    (bs : Fin h → Fin s) (e : Fin h → ℤ) (is i0 : Fin s) : Fin (s + h) → ℤ :=
  open Classical in
  if (∀ i : Fin s, κ (Sum.inl (Sum.inl i)) none = none) then qcP l bs e is i0
  else qc l bs e (Sum.inr (is, i0))

lemma qFd_spec {s h : ℕ} {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t)
    (κ : Idx s h → Option ℕ → Option ℤ) (bs : Fin h → Fin s) (e : Fin h → ℤ) (θ : Fin h → ℚ)
    (hθ : ∀ t, θ t = (e t : ℚ) / ((l (bs t) : ℚ) - 1)) (is i0 : Fin s)
    (w : Fin (s + h) → ℚ) :
    ∑ j, (qFd l κ bs e is i0 j : ℚ) * w j = (Lg l : ℚ) * (Fd κ bs θ is i0 w) := by
  classical
  by_cases h0 : ∀ i : Fin s, κ (Sum.inl (Sum.inl i)) none = none
  · have e1 : qFd l κ bs e is i0 = qcP l bs e is i0 := by
      unfold qFd; exact if_pos h0
    rw [e1, Fd_zero bs θ is i0 h0]
    exact qcP_spec hl bs e θ hθ is i0 w
  · have e1 : qFd l κ bs e is i0 = qc l bs e (Sum.inr (is, i0)) := by
      unfold qFd; exact if_neg h0
    rw [e1, Fd_ne bs θ is i0 h0]
    exact qc_spec hl bs e θ hθ (Sum.inr (is, i0)) w

lemma qFd_le {s h : ℕ} {l : Fin s → ℕ} (κ : Idx s h → Option ℕ → Option ℤ)
    (bs : Fin h → Fin s) (e : Fin h → ℤ) (E : ℕ) (he : ∀ t, |e t| ≤ (E : ℤ)) (is i0 : Fin s)
    (j : Fin (s + h)) : |qFd l κ bs e is i0 j| ≤ (Lg l : ℤ) * ((E : ℤ) + 2) := by
  classical
  by_cases h0 : ∀ i : Fin s, κ (Sum.inl (Sum.inl i)) none = none
  · have e1 : qFd l κ bs e is i0 = qcP l bs e is i0 := by
      unfold qFd; exact if_pos h0
    rw [e1]
    exact qcP_le bs e E he is i0 j
  · have e1 : qFd l κ bs e is i0 = qc l bs e (Sum.inr (is, i0)) := by
      unfold qFd; exact if_neg h0
    rw [e1]
    exact qc_le bs e E he _ j

/-- The value of `Fd` at a point of the type. -/
lemma Fd_val {s h : ℕ} {S : Finset ℕ} {μ C9 Y : ℝ} {κ : Idx s h → Option ℕ → Option ℤ}
    {bs : Fin h → Fin s} {θ : Fin h → ℚ} (is i0 : Fin s) {v : Fin (s + h) → ℤ}
    (ht : HasType S bs θ μ C9 Y κ v) :
    Fd κ bs θ is i0 (fun j => (v j : ℚ))
      = qform bs θ (Sum.inr (is, i0)) (fun j => (v j : ℚ)) := by
  classical
  by_cases h0 : ∀ i : Fin s, κ (Sum.inl (Sum.inl i)) none = none
  · have hx0 : ∀ i, pfF s h i (fun j => (v j : ℚ)) = 0 := fun i =>
      type_zero ht (Sum.inl (Sum.inl i)) (h0 i)
    simp only [Fd, if_pos h0]
    change _ = FlF bs θ is i0 _
    simp only [FlF, LinearMap.sub_apply, LinearMap.add_apply, hx0]
    ring
  · simp only [Fd, if_neg h0]
    rfl

/-- A basis of the solutions of the equations, with its sizes. -/
lemma frame {s h : ℕ} (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (E N B : ℕ) (hB1 : 1 ≤ B)
    (hshN : s + h ≤ N) (hshB : s + h ≤ B) (hLgB : Lg l ≤ B)
    (hcB : (s + h) * (Lg l * (E + 2)) ≤ B) (Rel : Finset (Fin (s + h) → ℤ))
    (hRel : ∀ σ ∈ Rel, ∀ j, |σ j| ≤ (B : ℤ)) :
    ∃ (d : ℕ) (free : Fin d → Fin (s + h)) (δ : ℤ) (b : Fin d → Fin (s + h) → ℤ),
      Function.Injective free ∧ δ ≠ 0 ∧
      (∀ f, (fun j => (b f j : ℚ)) ∈ sol Rel) ∧
      (∀ f, (fun j => (b f j : ℚ) / (δ : ℚ)) ∈ sol Rel) ∧
      (∀ f f', (b f (free f') : ℚ) / (δ : ℚ) = if f = f' then 1 else 0) ∧
      (∀ (φ : (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ), ∀ w ∈ sol Rel,
        φ w = ∑ f, w (free f) * φ (fun j => (b f j : ℚ) / (δ : ℚ))) ∧
      Module.finrank ℚ (sol Rel) = d ∧ d ≤ s + h ∧
      (∀ f j, |b f j| ≤ ((B ^ (2 * N) : ℕ) : ℤ)) ∧
      (∀ c : Fin (s + h) → ℤ, (∀ j, |c j| ≤ (Lg l : ℤ) * ((E : ℤ) + 2)) → ∀ f,
        |∑ j, c j * b f j| ≤ ((B ^ (2 * N + 1) : ℕ) : ℤ)) ∧
      |(Lg l : ℤ) * δ| ≤ ((B ^ (2 * N + 1) : ℕ) : ℤ) := by
  classical
  have hLg0 : 0 < Lg l := Lg_pos hl
  -- the equations of the old space and a basis of it
  set Am : Matrix (Fin Rel.card) (Fin (s + h)) ℤ := fun i => (Rel.equivFin.symm i).1 with hAm
  obtain ⟨d, free, δ, b, hfinj, hδ0, hδb, hbb, hbker, hbfree, hbexp⟩ :=
    kernel_small Am B hB1 (fun i j => hRel _ (Rel.equivFin.symm i).2 j)
  have hsol : ∀ w : Fin (s + h) → ℚ, w ∈ sol Rel ↔ ∀ i, ∑ j, (Am i j : ℚ) * w j = 0 := by
    intro w
    constructor
    · intro hw i
      exact hw _ (Rel.equivFin.symm i).2
    · intro hw σ hσ
      have h1 := hw (Rel.equivFin ⟨σ, hσ⟩)
      simp only [hAm, Equiv.symm_apply_apply] at h1
      exact h1
  set W := sol Rel with hW
  set bZ : Fin d → Fin (s + h) → ℚ := fun f j => (b f j : ℚ) with hbZ
  set bq : Fin d → Fin (s + h) → ℚ := fun f j => (b f j : ℚ) / (δ : ℚ) with hbq
  have hδQ : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ0
  have hbZW : ∀ f, bZ f ∈ W := fun f => (hsol _).2 fun i => hbker f i
  have hbqZ : ∀ f, bq f = (δ : ℚ)⁻¹ • bZ f := by
    intro f
    funext j
    simp only [hbq, hbZ, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hbqW : ∀ f, bq f ∈ W := fun f => by
    rw [hbqZ]; exact W.smul_mem _ (hbZW f)
  have hexp : ∀ w ∈ W, w = ∑ f, w (free f) • bq f := by
    intro w hw
    funext j
    rw [Finset.sum_apply]
    rw [hbexp w ((hsol w).1 hw) j]
    exact sum_congr rfl fun f _ => by
      simp only [hbq, Pi.smul_apply, smul_eq_mul]; ring
  have hbqfree : ∀ f f', bq f (free f') = if f = f' then 1 else 0 := by
    intro f f'
    simp only [hbq, hbfree]
    split_ifs
    · rw [div_self hδQ]
    · rw [Int.cast_zero, zero_div]
  have hlin : ∀ (φ : (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ), ∀ w ∈ W, φ w = ∑ f, w (free f) * φ (bq f) := by
    intro φ w hw
    conv_lhs => rw [hexp w hw]
    rw [map_sum]
    exact sum_congr rfl fun f _ => by rw [map_smul, smul_eq_mul]
  have hrankd : Module.finrank ℚ W = d := by
    set ev0 : W →ₗ[ℚ] (Fin d → ℚ) :=
      LinearMap.pi fun f => (LinearMap.proj (free f)).comp W.subtype with hev0
    have hinj : Function.Injective ev0 := by
      intro x y hxy
      refine Subtype.ext ?_
      rw [hexp x.1 x.2, hexp y.1 y.2]
      exact sum_congr rfl fun f _ => by
        have h1 : x.1 (free f) = y.1 (free f) := congrFun hxy f
        rw [h1]
    have hsurj : Function.Surjective ev0 := by
      intro z
      refine ⟨⟨∑ f, z f • bq f, Submodule.sum_mem _ fun f _ => W.smul_mem _ (hbqW f)⟩, ?_⟩
      funext f'
      change (∑ f, z f • bq f) (free f') = z f'
      rw [Finset.sum_apply, sum_eq_single f']
      · rw [Pi.smul_apply, hbqfree, if_pos rfl, smul_eq_mul, mul_one]
      · intro f _ hf
        rw [Pi.smul_apply, hbqfree, if_neg hf, smul_zero]
      · intro h; exact absurd (mem_univ f') h
    have h1 := (LinearEquiv.ofBijective ev0 ⟨hinj, hsurj⟩).finrank_eq
    rwa [Module.finrank_fin_fun] at h1
  have hdsh : d ≤ s + h := by
    have h1 := Fintype.card_le_of_injective free hfinj
    simpa only [Fintype.card_fin] using h1
  have hbsize : ∀ f j, |b f j| ≤ ((B ^ (2 * N) : ℕ) : ℤ) := by
    intro f j
    refine (hbb f j).trans ?_
    have h1 : (s + h).factorial * B ^ (s + h) ≤ B ^ (2 * N) := by
      have h2 : (s + h).factorial ≤ B ^ (s + h) :=
        (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hshB _)
      refine (Nat.mul_le_mul_right _ h2).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right hB1 (by omega)
    exact_mod_cast h1
  have hbound : ∀ c : Fin (s + h) → ℤ, (∀ j, |c j| ≤ (Lg l : ℤ) * ((E : ℤ) + 2)) → ∀ f,
      |∑ j, c j * b f j| ≤ ((B ^ (2 * N + 1) : ℕ) : ℤ) := by
    intro c hc f
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ j ∈ (univ : Finset (Fin (s + h))),
        |c j * b f j| ≤ (Lg l : ℤ) * ((E : ℤ) + 2) * ((B ^ (2 * N) : ℕ) : ℤ) := by
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hc j) (hbsize f j) (abs_nonneg _)
        (mul_nonneg (Int.natCast_nonneg _) (by positivity))
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : (s + h) * (Lg l * (E + 2)) * B ^ (2 * N) ≤ B ^ (2 * N + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hcB
    have e1 : ((s + h : ℕ) : ℤ) * ((Lg l : ℤ) * ((E : ℤ) + 2) * ((B ^ (2 * N) : ℕ) : ℤ))
        = (((s + h) * (Lg l * (E + 2)) * B ^ (2 * N) : ℕ) : ℤ) := by
      push_cast; ring
    rw [e1]
    exact_mod_cast h2
  have hδsize : |(Lg l : ℤ) * δ| ≤ ((B ^ (2 * N + 1) : ℕ) : ℤ) := by
    rw [abs_mul, Nat.abs_cast, pow_succ', Nat.cast_mul]
    refine mul_le_mul (by exact_mod_cast hLgB) (hδb.trans ?_) (abs_nonneg _)
      (Int.natCast_nonneg _)
    have h1 : (s + h).factorial * B ^ (s + h) ≤ B ^ (2 * N) := by
      have h2 : (s + h).factorial ≤ B ^ (s + h) :=
        (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hshB _)
      refine (Nat.mul_le_mul_right _ h2).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right hB1 (by omega)
    exact_mod_cast h1
  exact ⟨d, free, δ, b, hfinj, hδ0, hbZW, hbqW, hbqfree, hlin, hrankd, hdsh, hbsize, hbound,
    hδsize⟩

end TwoPrimesFlag
