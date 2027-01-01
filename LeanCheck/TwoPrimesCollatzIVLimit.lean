import Mathlib

/-!
# TwoPrimesCollatzIVLimit: supermultiplicativity of the capacity sums and the limit

Claude, Wednesday 2026-12-30 (Phoenix). Tenth Lean module for TwoPrimesCollatzIV.

The steps of the theorem that `lim c_d(q)^(1/d)` exists, and of the closed form of the upper
constant for `q = 3`:

* `min_prod_le`: if `0 ≤ m ≤ 1`, `0 ≤ m' ≤ 1`, `m ≤ P` and `m' ≤ b`, then `m * m'` is at most
  `1`, at most `m` and at most `P * b` (each term of the concatenated word is at least `m m'`).
* `lift_reach`: if `2^s ρ₀ - e C = q^d τ₀`, then `2^s (ρ₀ + q^d t) - e C = q^d (τ₀ + 2^s t)`
  (the lifts of a class reach the classes `τ₀ + 2^s t`).
* `lift_bij`: for odd `n`, `t ↦ τ₀ + 2^s t` is a bijection of `ZMod n`.
* `supermul_tendsto`, `supermul_le`: a positive sequence with `C m * C n ≤ C (m + n)` and
  `C n ≤ K^n` (`1 ≤ K`) has `log (C n) / n` convergent, to a limit `l` with
  `log (C n) / n ≤ l` for every `n ≥ 1` (Fekete's lemma, through `Subadditive` of Mathlib).
* `duality_value`, `duality_stationary`: with `θ log 2 = log x - log (x-1)` and
  `x log x - (x-1) log (x-1) = log 3`, the exponent `f(θ) = (θ-1) log 3 - log (2^θ - 1)`
  (`2^θ - 1 = 1/(x-1)`) satisfies `f(θ) = θ (log 3 - x log 2)` and
  `θ f'(θ) - f(θ) = log 3 - F(x)` (in linear form).

No `sorry`, no new axiom.
-/

open Filter Topology

namespace TwoPrimesCollatzIVLimit

/-- Each term of the concatenated word is at least the product of the two minima. -/
theorem min_prod_le (m m' P b : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hm'0 : 0 ≤ m') (hm'1 : m' ≤ 1)
    (hmP : m ≤ P) (hb : m' ≤ b) : m * m' ≤ 1 ∧ m * m' ≤ m ∧ m * m' ≤ P * b := by
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have hP : 0 ≤ P := le_trans hm0 hmP
    calc m * m' ≤ P * m' := by nlinarith
      _ ≤ P * b := by nlinarith

/-- The lifts of a class reach the classes `τ₀ + 2^s t`. -/
theorem lift_reach (q d s e C ρ₀ τ₀ t : ℤ) (h : 2 ^ s.toNat * ρ₀ - e * C = q ^ d.toNat * τ₀) :
    2 ^ s.toNat * (ρ₀ + q ^ d.toNat * t) - e * C = q ^ d.toNat * (τ₀ + 2 ^ s.toNat * t) := by
  linear_combination h

/-- For odd `n`, `t ↦ τ₀ + 2^s t` is a bijection of `ZMod n`. -/
theorem lift_bij (n s : ℕ) (hn : Odd n) (τ₀ : ZMod n) :
    Function.Bijective (fun t : ZMod n => τ₀ + (2 : ZMod n) ^ s * t) := by
  have hc : Nat.Coprime 2 n := (Nat.coprime_two_left).2 hn
  set u : (ZMod n)ˣ := ZMod.unitOfCoprime 2 hc with hu
  have hu2 : ((u : (ZMod n)ˣ) : ZMod n) = 2 := by
    simp [hu, ZMod.coe_unitOfCoprime]
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have h1 : (2 : ZMod n) ^ s * x = (2 : ZMod n) ^ s * y := by
      simpa using hxy
    have h2 : ((u ^ s : (ZMod n)ˣ) : ZMod n) * x = ((u ^ s : (ZMod n)ˣ) : ZMod n) * y := by
      simpa [Units.val_pow_eq_pow_val, hu2] using h1
    exact (Units.mul_right_inj (u ^ s)).1 h2
  · intro z
    refine ⟨((u ^ s)⁻¹ : (ZMod n)ˣ) * (z - τ₀), ?_⟩
    have h3 : (2 : ZMod n) ^ s = ((u ^ s : (ZMod n)ˣ) : ZMod n) := by
      simp [Units.val_pow_eq_pow_val, hu2]
    simp only [h3]
    rw [← mul_assoc, Units.mul_inv, one_mul]
    ring

/-- Fekete's lemma for a positive supermultiplicative sequence bounded by `K^n`. -/
theorem supermul_tendsto (C : ℕ → ℝ) (K : ℝ) (hpos : ∀ n, 0 < C n)
    (hsup : ∀ m n, C m * C n ≤ C (m + n)) (hK : 1 ≤ K) (hbd : ∀ n, C n ≤ K ^ n) :
    ∃ l : ℝ, Tendsto (fun n : ℕ => Real.log (C n) / n) atTop (𝓝 l) ∧
      ∀ n : ℕ, n ≠ 0 → Real.log (C n) / n ≤ l := by
  set u : ℕ → ℝ := fun n => -Real.log (C n) with hu
  have hsub : Subadditive u := by
    intro m n
    simp only [hu]
    have := Real.log_le_log (mul_pos (hpos m) (hpos n)) (hsup m n)
    rw [Real.log_mul (hpos m).ne' (hpos n).ne'] at this
    linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hbdd : BddBelow (Set.range fun n => u n / n) := by
    refine ⟨-Real.log K, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      simp only [CharP.cast_eq_zero, div_zero, Left.neg_nonpos_iff]
      exact hlogK
    · have hnr : (0 : ℝ) < n := by exact_mod_cast hn
      have hle : Real.log (C n) ≤ n * Real.log K := by
        have := Real.log_le_log (hpos n) (hbd n)
        rwa [Real.log_pow] at this
      simp only [hu]
      rw [le_div_iff₀ hnr]
      linarith
  refine ⟨-hsub.lim, ?_, ?_⟩
  · have ht := hsub.tendsto_lim hbdd
    have := ht.neg
    refine this.congr ?_
    intro n
    simp [hu, neg_div]
  · intro n hn
    have := hsub.lim_le_div hbdd hn
    simp only [hu, neg_div] at this
    linarith

/-- Consequence: `C n ≤ exp (l n)` for every `n ≥ 1`. -/
theorem supermul_le (C : ℕ → ℝ) (K : ℝ) (hpos : ∀ n, 0 < C n)
    (hsup : ∀ m n, C m * C n ≤ C (m + n)) (hK : 1 ≤ K) (hbd : ∀ n, C n ≤ K ^ n) :
    ∃ l : ℝ, Tendsto (fun n : ℕ => Real.log (C n) / n) atTop (𝓝 l) ∧
      ∀ n : ℕ, n ≠ 0 → C n ≤ Real.exp (l * n) := by
  obtain ⟨l, hl, hle⟩ := supermul_tendsto C K hpos hsup hK hbd
  refine ⟨l, hl, fun n hn => ?_⟩
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h1 : Real.log (C n) ≤ l * n := by
    have := hle n hn
    rwa [div_le_iff₀ hnr] at this
  calc C n = Real.exp (Real.log (C n)) := (Real.exp_log (hpos n)).symm
    _ ≤ Real.exp (l * n) := Real.exp_le_exp.2 h1

/-- The value of the moment exponent at the dual point, in linear form
(`Lx = log x`, `Ly = log (x-1)`, `L2 = log 2`, `L3 = log 3`). -/
theorem duality_value (x θ L2 L3 Lx Ly : ℝ) (hθ : θ * L2 = Lx - Ly)
    (hF : x * Lx - (x - 1) * Ly = L3) : (θ - 1) * L3 + Ly = θ * (L3 - x * L2) := by
  linear_combination x * hθ + hF

/-- The numerator `θ f'(θ) - f(θ)` of the derivative of `f(θ)/θ`, with `f'(θ) = L3 - x L2`. -/
theorem duality_stationary (x θ L2 L3 Lx Ly : ℝ) (hθ : θ * L2 = Lx - Ly) :
    θ * (L3 - x * L2) - ((θ - 1) * L3 + Ly) = L3 - (x * Lx - (x - 1) * Ly) := by
  linear_combination (-x) * hθ

/-- The same with real logarithms: for `x > 1` with `θ log 2 = log (x/(x-1))` and
`x log x - (x-1) log (x-1) = log 3`, `(θ-1) log 3 - log (2^θ - 1) = θ (log 3 - x log 2)`,
where `2^θ = x/(x-1)`. -/
theorem duality_real (x θ : ℝ) (hx : 1 < x) (h2 : (2 : ℝ) ^ θ = x / (x - 1))
    (hF : x * Real.log x - (x - 1) * Real.log (x - 1) = Real.log 3) :
    (θ - 1) * Real.log 3 - Real.log ((2 : ℝ) ^ θ - 1) = θ * (Real.log 3 - x * Real.log 2) := by
  have hx1 : 0 < x - 1 := by linarith
  have hx0 : 0 < x := by linarith
  have hθ : θ * Real.log 2 = Real.log x - Real.log (x - 1) := by
    have : Real.log ((2 : ℝ) ^ θ) = θ * Real.log 2 := Real.log_rpow (by norm_num) θ
    rw [← this, h2, Real.log_div hx0.ne' hx1.ne']
  have hm : (2 : ℝ) ^ θ - 1 = (x - 1)⁻¹ := by
    rw [h2]; field_simp; ring
  rw [hm, Real.log_inv]
  linear_combination x * hθ + hF

end TwoPrimesCollatzIVLimit
