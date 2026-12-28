import Mathlib

/-!
# PGeight: algebraic steps of Theorem `thm:polyholes` and Proposition `prop:perfectpowerresonance`

* `irrational_root`: for a prime `p` and `k ≥ 2`, a real `x` with `x ^ k = p ^ (k - 1)` is
  irrational (the number `p ^ (1 - 1/k)` of Theorem `thm:polyholes`).
* `pure_power_of_scaling`: if `G(c y) = c^k G(y)` as polynomials over `ℚ` with `c ≥ 2`, then
  `G = g y^k`.
* `shifted_pure_power`: if `F(c x + (c-1) s) = c^k F(x)` for infinitely many rational `x`,
  then `F = g (x + s)^k` for some `g`.
* `resonance_converse`: for `F = a (x + s)^k` and `n = c m + (c-1) s`, `F(n) = c^k F(m)`.

Not formalized: the asymptotic steps (the binomial expansion of `F^{1/k}` giving
`n - c m → (c-1) s`, and `m_{j+1} - m_j → p^{1-1/k}`).
-/

namespace PG
namespace EightPolyHoles

open Polynomial

/-- `p^{1-1/k}` is irrational: no real `x` with `x^k = p^(k-1)` is rational. -/
theorem irrational_root {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) {x : ℝ}
    (hx : x ^ k = (p : ℝ) ^ (k - 1)) : Irrational x := by
  haveI := Fact.mk hp
  have hm : ((p : ℤ) ^ (k - 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  refine irrational_nrt_of_n_not_dvd_multiplicity k hm p (by push_cast; exact hx) ?_
  rw [multiplicity_pow_self_of_prime (Nat.prime_iff_prime_int.1 hp)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- If `G(c y) = c^k G(y)` with `c ≥ 2`, all coefficients of `G` except the `k`-th vanish. -/
theorem pure_power_of_scaling (G : ℚ[X]) (c : ℚ) (hc : 2 ≤ c) (k : ℕ)
    (h : G.comp (C c * X) = C (c ^ k) * G) : G = C (G.coeff k) * X ^ k := by
  ext i
  have hi := congrArg (fun P => P.coeff i) h
  simp only [comp_C_mul_X_coeff, coeff_C_mul] at hi
  rw [coeff_C_mul_X_pow]
  split_ifs with hik
  · subst hik; rfl
  · have hne : c ^ i ≠ c ^ k := by
      intro he
      exact hik (pow_right_injective₀ (by linarith) (by linarith) he)
    by_contra hg
    exact hne (mul_left_cancel₀ hg (by linarith [hi]))

/-- From `F(c x + (c-1) s) = c^k F(x)` at infinitely many points to `F = g (x+s)^k`. -/
theorem shifted_pure_power (F : ℚ[X]) (c s : ℚ) (hc : 2 ≤ c) (k : ℕ)
    (h : {x : ℚ | F.eval (c * x + (c - 1) * s) = c ^ k * F.eval x}.Infinite) :
    ∃ g : ℚ, F = C g * (X + C s) ^ k := by
  have hid : F.comp (C c * X + C ((c - 1) * s)) = C (c ^ k) * F :=
    eq_of_infinite_eval_eq _ _ (by simpa using h)
  let G : ℚ[X] := F.comp (X - C s)
  have hG : G.comp (C c * X) = C (c ^ k) * G := by
    apply Polynomial.funext
    intro y
    have := congrArg (fun P => P.eval (y - s)) hid
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X] at this
    simp only [G, eval_comp, eval_mul, eval_C, eval_X, eval_sub]
    rw [← this]; congr 1; ring
  refine ⟨G.coeff k, ?_⟩
  have hp := pure_power_of_scaling G c hc k hG
  have hF : F = G.comp (X + C s) := by
    simp only [G, comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X]
  rw [hF, hp]
  simp [mul_comp]

/-- The converse: shifted pure powers satisfy the identity along `n = c m + (c-1) s`. -/
theorem resonance_converse (a c s m : ℚ) (k : ℕ) :
    (C a * (X + C s) ^ k).eval (c * m + (c - 1) * s) = c ^ k * (C a * (X + C s) ^ k).eval m := by
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
  rw [show c * m + (c - 1) * s + s = c * (m + s) by ring, mul_pow]; ring

end EightPolyHoles
end PG
