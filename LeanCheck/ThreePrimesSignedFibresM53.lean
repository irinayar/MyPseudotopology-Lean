import Mathlib

/-!
# ThreePrimesSignedFibresM53: exact correlation decomposition and dispersion identity

Elementary finite Fourier analysis behind the signed sums of fibre transforms.
Write `e x = exp (2 π i x)`.

* `sq_norm_sum_split`: for a finite family `W i` of complex numbers,
  `‖∑ W i‖² = ∑ ‖W i‖² + ∑_i ∑_{j ≠ i} Re (W i * conj (W j))`; the off-diagonal numerator is real.
* `sq_norm_sum_le_of_offdiag`: if the off-diagonal sum is `≤ -(1 - ε) ∑ ‖W i‖²`, then
  `‖∑ W i‖² ≤ ε ∑ ‖W i‖²`.
* `gamma_identity`: with `D = ∑ ‖W i‖² ≠ 0` and `Γ = (off-diagonal sum) / D`,
  `‖∑ W i‖² = (1 + Γ) D` and `Γ ≥ -1`: the exact decomposition `|S|² = (1 + Γ) ∑ |W|²`.
* `collision_free_energy`, `no_cancellation_common_phase`: if every `W i` is `0` or of modulus one,
  then `∑ ‖W i‖²` is the number of nonzero terms; if the nonzero terms share one phase `w`,
  there is no cancellation: `‖∑ W i‖` is that number (the obstruction).
* `char_orthogonality`: `(1/Q) ∑_{k < Q} e (k (z - c) / Q)` is `1` if `Q ∣ z - c`, else `0`.
* `dispersion_identity_one`, `dispersion_identity`: the exact dispersion identity of a (double)
  Chinese-remainder fibre array,
  `∑_k ∑_j ‖∑_c ∑_y W c y e (k c / Q + j y / M)‖² = Q M ∑_c ∑_y ‖W c y‖²`.
No `sorry`, no new axiom.
-/

namespace ThreePrimesSignedFibresM53

open Finset

/-- `e x = exp (2 π i x)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

lemma norm_sq_eq_re_mul_conj (z : ℂ) : ‖z‖ ^ 2 = (z * (starRingEnd ℂ) z).re := by
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Exact correlation decomposition: `‖∑ W i‖² = ∑ ‖W i‖² + ∑_i ∑_{j ≠ i} Re (W i conj (W j))`. -/
theorem sq_norm_sum_split {ι : Type*} [Fintype ι] [DecidableEq ι] (W : ι → ℂ) :
    ‖∑ i, W i‖ ^ 2 = ∑ i, ‖W i‖ ^ 2
      + ∑ i, ∑ j ∈ Finset.univ.erase i, (W i * (starRingEnd ℂ) (W j)).re := by
  rw [norm_sq_eq_re_mul_conj, map_sum, Finset.sum_mul_sum, Complex.re_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← norm_sq_eq_re_mul_conj]

/-- If the off-diagonal sum is `≤ -(1 - ε) ∑ ‖W i‖²` then `‖∑ W i‖² ≤ ε ∑ ‖W i‖²`. -/
theorem sq_norm_sum_le_of_offdiag {ι : Type*} [Fintype ι] [DecidableEq ι] (W : ι → ℂ) (ε : ℝ)
    (h : ∑ i, ∑ j ∈ Finset.univ.erase i, (W i * (starRingEnd ℂ) (W j)).re
      ≤ -(1 - ε) * ∑ i, ‖W i‖ ^ 2) :
    ‖∑ i, W i‖ ^ 2 ≤ ε * ∑ i, ‖W i‖ ^ 2 := by
  rw [sq_norm_sum_split]
  linarith

/-- The exact identity `‖∑ W i‖² = (1 + Γ) D` with `Γ ≥ -1`, `D = ∑ ‖W i‖²`,
`Γ` the normalised off-diagonal sum. -/
theorem gamma_identity {ι : Type*} [Fintype ι] [DecidableEq ι] (W : ι → ℂ)
    (hD : ∑ i, ‖W i‖ ^ 2 ≠ 0) :
    ‖∑ i, W i‖ ^ 2 =
        (1 + (∑ i, ∑ j ∈ Finset.univ.erase i, (W i * (starRingEnd ℂ) (W j)).re)
          / ∑ i, ‖W i‖ ^ 2) * ∑ i, ‖W i‖ ^ 2 ∧
      -1 ≤ (∑ i, ∑ j ∈ Finset.univ.erase i, (W i * (starRingEnd ℂ) (W j)).re)
          / ∑ i, ‖W i‖ ^ 2 := by
  have hpos : 0 < ∑ i, ‖W i‖ ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hD)
  have hs := sq_norm_sum_split W
  constructor
  · rw [add_mul, one_mul, div_mul_cancel₀ _ hD]
    exact hs
  · rw [le_div_iff₀ hpos]
    have := sq_nonneg ‖∑ i, W i‖
    linarith

/-- Collision-free energy: if every `W i` is `0` or of modulus one, `∑ ‖W i‖²` is the number of
nonzero terms. -/
theorem collision_free_energy {ι : Type*} [Fintype ι] [DecidableEq ι] (W : ι → ℂ)
    (h : ∀ i, W i = 0 ∨ ‖W i‖ = 1) :
    ∑ i, ‖W i‖ ^ 2 = ((Finset.univ.filter (fun i => W i ≠ 0)).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h i with h0 | h1
  · simp [h0]
  · have : W i ≠ 0 := by
      intro h0; rw [h0] at h1; simp at h1
    simp [this, h1]

/-- The obstruction: a collision-free configuration with a common phase `w` has no cancellation,
`‖∑ W i‖` equals the number of nonzero terms. -/
theorem no_cancellation_common_phase {ι : Type*} [Fintype ι] [DecidableEq ι] (W : ι → ℂ)
    (w : ℂ) (hw : ‖w‖ = 1) (h : ∀ i, W i = 0 ∨ W i = w) :
    ‖∑ i, W i‖ = ((Finset.univ.filter (fun i => W i ≠ 0)).card : ℝ) := by
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0] at hw; simp at hw
  have hsum : ∑ i, W i = ((Finset.univ.filter (fun i => W i ≠ 0)).card : ℂ) * w := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h i with h0 | h1
    · simp [h0]
    · have : W i ≠ 0 := by rw [h1]; exact hw0
      simp [h1]
  rw [hsum, norm_mul, hw, mul_one]
  simp

/-- Orthogonality of characters, integer form:
`(1/Q) ∑_{k < Q} e (k (z - c) / Q) = 1` if `Q ∣ z - c`, else `0`. -/
theorem char_orthogonality (Q : ℕ) [NeZero Q] (z c : ℤ) :
    (1 / (Q : ℂ)) * ∑ k ∈ Finset.range Q, e ((k : ℝ) * ((z - c : ℤ) : ℝ) / Q)
      = if (Q : ℤ) ∣ z - c then 1 else 0 := by
  have hQ : (Q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  set d : ℤ := z - c with hd
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((d : ℝ) / Q)) with hζ
  have hterm : ∀ k : ℕ, e ((k : ℝ) * (d : ℝ) / Q) = ζ ^ k := by
    intro k
    rw [hζ, ← Complex.exp_nat_mul, e]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  have hζQ : ζ ^ Q = 1 := by
    rw [hζ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨d, ?_⟩
    push_cast
    field_simp
  by_cases hdv : (Q : ℤ) ∣ d
  · simp only [hdv, ↓reduceIte]
    obtain ⟨m, hm⟩ := hdv
    have : ζ = 1 := by
      rw [hζ, Complex.exp_eq_one_iff]
      refine ⟨m, ?_⟩
      rw [hm]
      push_cast
      field_simp
    rw [this]
    simp [hQ]
  · simp only [hdv, ↓reduceIte]
    have hne : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      apply hdv
      refine ⟨m, ?_⟩
      field_simp at hm
      exact_mod_cast hm
    rw [geom_sum_eq hne, hζQ]
    simp

/-! ### The orthogonality on `ZMod Q` and the dispersion identity -/

section Dispersion

open ZMod

lemma e_eq_stdAddChar (Q : ℕ) [NeZero Q] (k c : ZMod Q) :
    e ((k.val * c.val : ℝ) / Q) = stdAddChar (k * c) := by
  have h : (((k.val * c.val : ℕ) : ℤ) : ZMod Q) = k * c := by
    push_cast
    simp
  rw [← h, stdAddChar_coe, e]
  congr 1
  push_cast
  ring

lemma sum_stdAddChar_mul (Q : ℕ) [NeZero Q] (t : ZMod Q) :
    ∑ k : ZMod Q, stdAddChar (k * t) = if t = 0 then (Q : ℂ) else 0 := by
  simpa [ZMod.card] using AddChar.sum_mulShift (R := ZMod Q) (R' := ℂ) t (isPrimitive_stdAddChar Q)

/-- Parseval for the character transform, with the standard additive character. -/
lemma plancherel_std (Q : ℕ) [NeZero Q] (W : ZMod Q → ℂ) :
    ∑ k : ZMod Q, ‖∑ c, W c * stdAddChar (k * c)‖ ^ 2 = Q * ∑ c, ‖W c‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hn : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
    intro z; rw [Complex.mul_conj', Complex.ofReal_pow]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, hn]
  have key : ∀ k : ZMod Q,
      (∑ c, W c * stdAddChar (k * c)) * (starRingEnd ℂ) (∑ c, W c * stdAddChar (k * c))
      = ∑ c, ∑ d, W c * (starRingEnd ℂ) (W d) * stdAddChar (k * (c - d)) := by
    intro k
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul (starRingEnd ℂ), ← AddChar.map_neg_eq_conj, show k * (c - d) = k * c + -(k * d) by ring,
      AddChar.map_add_eq_mul]
    ring
  simp_rw [key]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [← Finset.mul_sum, sum_stdAddChar_mul, sub_eq_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  rw [e, e, e, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- One-dimensional exact dispersion identity (Parseval on `ℤ / Q`):
`∑_k ‖∑_c W c e (k c / Q)‖² = Q ∑_c ‖W c‖²`. -/
theorem dispersion_identity_one (Q : ℕ) [NeZero Q] (W : ZMod Q → ℂ) :
    ∑ k : ZMod Q, ‖∑ c : ZMod Q, W c * e ((k.val * c.val : ℝ) / Q)‖ ^ 2
      = Q * ∑ c : ZMod Q, ‖W c‖ ^ 2 := by
  simp_rw [e_eq_stdAddChar]
  exact plancherel_std Q W

/-- Two-dimensional exact dispersion identity of a double Chinese-remainder fibre array:
`∑_k ∑_j ‖∑_c ∑_y W c y e (k c / Q + j y / M)‖² = Q M ∑_c ∑_y ‖W c y‖²`. -/
theorem dispersion_identity (Q M : ℕ) [NeZero Q] [NeZero M] (W : ZMod Q → ZMod M → ℂ) :
    ∑ k : ZMod Q, ∑ j : ZMod M,
        ‖∑ c : ZMod Q, ∑ y : ZMod M,
          W c y * e ((k.val * c.val : ℝ) / Q + (j.val * y.val : ℝ) / M)‖ ^ 2
      = Q * M * ∑ c : ZMod Q, ∑ y : ZMod M, ‖W c y‖ ^ 2 := by
  have h1 : ∀ (k : ZMod Q) (j : ZMod M),
      ∑ c : ZMod Q, ∑ y : ZMod M, W c y * e ((k.val * c.val : ℝ) / Q + (j.val * y.val : ℝ) / M)
      = ∑ c : ZMod Q, (∑ y : ZMod M, W c y * stdAddChar (j * y)) * stdAddChar (k * c) := by
    intro k j
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [e_add, e_eq_stdAddChar, e_eq_stdAddChar]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ j : ZMod M,
      ∑ k : ZMod Q, ‖∑ c : ZMod Q, (∑ y : ZMod M, W c y * stdAddChar (j * y)) * stdAddChar (k * c)‖ ^ 2
      = Q * ∑ c : ZMod Q, ‖∑ y : ZMod M, W c y * stdAddChar (j * y)‖ ^ 2 :=
    fun j => plancherel_std Q (fun c => ∑ y : ZMod M, W c y * stdAddChar (j * y))
  simp_rw [h2]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h3 : ∀ c : ZMod Q,
      ∑ j : ZMod M, ‖∑ y : ZMod M, W c y * stdAddChar (j * y)‖ ^ 2
      = M * ∑ y : ZMod M, ‖W c y‖ ^ 2 := fun c => plancherel_std M (W c)
  simp_rw [h3]
  rw [← Finset.mul_sum, mul_assoc]

end Dispersion

end ThreePrimesSignedFibresM53
