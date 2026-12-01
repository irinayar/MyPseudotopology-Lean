import LeanCheck.ThreePrimesEffMainM31
import LeanCheck.MixedPrimeRadii

/-!
# ThreePrimesSupFormM51: the supremum form of the main statements

The articles write the metric as `P_p (k) = sup_{n ≥ 1} ‖k / p ^ (n ^ 2)‖`, and state the main theorems
as `P_{p_i} (k - b_i) < ε`.  The modules `ThreePrimesMainM28` (`diagonal_density`) and
`ThreePrimesEffMainM31` (`effective_density`) state them term by term: every `‖(k - b_i) / p_i ^ n ^ 2‖`
is less than `ε`.  Here the two theorems are restated with `P_p` itself,
`LeanCheck.MixedPrime.Pn (LeanCheck.MixedPrime.sqScales p) k`, the supremum over the scales
`p ^ n ^ 2`, `n ≥ 1`.

`Pn_sqScales_lt`: if every term is `< ε / 2`, the supremum is `≤ ε / 2 < ε`.
`diagonal_density_P_M51` and `effective_density_P_M51`: the two theorems with the same hypotheses, applied to `ε / 2`.
`term_lt_of_Pn_lt`: conversely, `P_p (k) < ε` gives every term `< ε`.
No new hypothesis is used.
-/

namespace ThreePrimesSupFormM51

open Real
open LeanCheck.MixedPrime (Pn sqScales mem_sqScales nrm nrm_eq Pn_le le_Pn)

/-- If every term `‖z / p ^ n ^ 2‖` is `< ε / 2`, then `P_p (z) < ε`. -/
lemma Pn_sqScales_lt (p : ℕ) (z : ℤ) (ε : ℝ) (hε : 0 < ε)
    (h : ∀ n : ℕ, |((z : ℤ) : ℝ) / (p : ℝ) ^ (n ^ 2)
        - round (((z : ℤ) : ℝ) / (p : ℝ) ^ (n ^ 2))| < ε / 2) :
    Pn (sqScales p) z < ε := by
  have hS : (sqScales p).Nonempty := ⟨p ^ (1 ^ 2), mem_sqScales (le_refl 1)⟩
  have hle : Pn (sqScales p) z ≤ ε / 2 := by
    apply Pn_le hS
    rintro q ⟨n, hn, rfl⟩
    rw [nrm_eq]
    have := h n
    push_cast
    exact this.le
  linarith

/-- Conversely `P_p (z) < ε` bounds every term. -/
lemma term_lt_of_Pn_lt (p : ℕ) (z : ℤ) (ε : ℝ) (h : Pn (sqScales p) z < ε) (n : ℕ) (hn : 1 ≤ n) :
    |((z : ℤ) : ℝ) / (p : ℝ) ^ (n ^ 2) - round (((z : ℤ) : ℝ) / (p : ℝ) ^ (n ^ 2))| < ε := by
  have h1 := le_Pn (mem_sqScales (ℓ := p) hn) z
  rw [nrm_eq] at h1
  push_cast at h1
  exact lt_of_le_of_lt h1 h

/-- Existence theorem with `P_{p_i} (k - b_i) < ε`; the hypotheses are those of `diagonal_density`. -/
theorem diagonal_density_P_M51 (p : Fin 3 → ℕ) (hp : ∀ i, 2 ≤ p i) (h01 : p 0 < p 1)
    (h12 : p 1 < p 2) (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (hM : ThreePrimesMainM28.TwoLogForms p) (hS : ThreePrimesMainM28.TwoTermSeparation p)
    (hGS : ThreePrimesRaysM17.NotQuadratic (sqrt (log (p 0)) / sqrt (log (p 1))))
    (b : Fin 3 → ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℤ, ∀ i : Fin 3, Pn (sqScales (p i)) (k - b i) < ε := by
  obtain ⟨k, hk⟩ := ThreePrimesMainM28.diagonal_density p hp h01 h12 hco hM hS hGS b (ε / 2)
    (half_pos hε)
  exact ⟨k, fun i => Pn_sqScales_lt (p i) (k - b i) ε hε (fun n => hk i n)⟩

/-- Effective theorem with `P_{p_i} (k - b_i) < ε`; the hypotheses are those of `effective_density`. -/
theorem effective_density_P_M51 (p : Fin 3 → ℕ) (hp : ∀ i, 2 ≤ p i) (h01 : p 0 < p 1)
    (h12 : p 1 < p 2) (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (hM : ThreePrimesMainM28.TwoLogForms p) (hS : ThreePrimesMainM28.TwoTermSeparation p)
    (hQ : ThreePrimesEffMainM31.QuadForms p) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∃ κ : ℕ, ∀ b : Fin 3 → ℤ, ∃ k : ℤ,
      (∀ i : Fin 3, Pn (sqScales (p i)) (k - b i) < ε) ∧
      |((k - b 0 : ℤ) : ℝ)|
        ≤ exp (C * log (2 + |((b 1 - b 0 : ℤ) : ℝ)| + |((b 2 - b 0 : ℤ) : ℝ)|) ^ κ) := by
  obtain ⟨C, κ, hC⟩ := ThreePrimesEffMainM31.effective_density p hp h01 h12 hco hM hS hQ (ε / 2)
    (half_pos hε)
  refine ⟨C, κ, fun b => ?_⟩
  obtain ⟨k, hk, hb⟩ := hC b
  exact ⟨k, fun i => Pn_sqScales_lt (p i) (k - b i) ε hε (fun n => hk i n), hb⟩

end ThreePrimesSupFormM51
