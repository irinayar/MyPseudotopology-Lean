import LeanCheck.TwoPrimesIntervalHyp

/-!
# TwoPrimes: one step of the descent

The subspaces of the descent are given by integer equations (`sol`).  A `Point` collects the data
at one height `Y`; its *type* `κ` records the sizes of finitely many numbers, rounded.  `step`:
for a subspace given by equations with entries at most `B` and a type `κ`, there are equations with
entries at most `B ^ G` for a smaller subspace, and boundedly many intervals of heights, such that
every point of this type in the old subspace, at a height `Y ≥ Θ log B` outside the intervals,
lies in the smaller one.
-/

namespace TwoPrimesFlag

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

variable {s h : ℕ}

/-- The solutions of a set of integer equations. -/
def sol {N : ℕ} (Rel : Finset (Fin N → ℤ)) : Submodule ℚ (Fin N → ℚ) where
  carrier := {w | ∀ ρ ∈ Rel, ∑ j, (ρ j : ℚ) * w j = 0}
  zero_mem' := fun ρ _ => by simp
  add_mem' := fun {a b} ha hb ρ hρ => by
    simp only [Pi.add_apply, mul_add, sum_add_distrib, ha ρ hρ, hb ρ hρ, add_zero]
  smul_mem' := fun c a ha ρ hρ => by
    have e : ∑ j, (ρ j : ℚ) * (c • a) j = c * ∑ j, (ρ j : ℚ) * a j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e, ha ρ hρ, mul_zero]

lemma mem_sol {N : ℕ} {Rel : Finset (Fin N → ℤ)} {w : Fin N → ℚ} :
    w ∈ sol Rel ↔ ∀ ρ ∈ Rel, ∑ j, (ρ j : ℚ) * w j = 0 := Iff.rfl

/-- New equations which some solution of the old ones violates make the space smaller. -/
lemma sol_lt {N : ℕ} (Rel new : Finset (Fin N → ℤ)) (w : Fin N → ℚ) (hw : w ∈ sol Rel)
    (ρ : Fin N → ℤ) (hρ : ρ ∈ new) (h : ∑ j, (ρ j : ℚ) * w j ≠ 0) :
    Module.finrank ℚ (sol (Rel ∪ new)) < Module.finrank ℚ (sol Rel) := by
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ ?_)
  · intro u hu σ hσ
    exact hu σ (mem_union_left _ hσ)
  · intro he
    rw [← he] at hw
    exact h (hw ρ (mem_union_right _ hρ))

/-- The size of a rational number at a place: `none` is the place at infinity. -/
noncomputable def nrm (pl : Option ℕ) (q : ℚ) : ℝ :=
  match pl with
  | none => |(q : ℝ)|
  | some r => (padicNorm r q : ℝ)

/-- The numbers whose sizes are recorded. -/
abbrev Idx (s h : ℕ) := (Fin s ⊕ Fin h) ⊕ (Fin s × Fin s)

noncomputable def qform (bs : Fin h → Fin s) (θ : Fin h → ℚ) :
    Idx s h → (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ
  | Sum.inl (Sum.inl i) => pfF s h i
  | Sum.inl (Sum.inr t) => pgF s h t
  | Sum.inr (i, j) => FlF bs θ i j

/-- The data of one height. -/
structure Point (l : Fin s → ℕ) (L : ℕ) (P C2 lc R δ0 ρ : ℝ) (bs : Fin h → Fin s) (θ : Fin h → ℚ)
    (i0 : Fin s) (Y : ℝ) where
  v : Fin (s + h) → ℤ
  c0 : ℝ
  c1 : ℝ
  m0 : Fin s → ℕ
  D : ℕ
  γ : Fin s → ℚ
  zg : Fin s → ℤ
  qu : Fin h → ℕ
  hc00 : 0 ≤ c0
  hc0u : c0 + ρ * Y ≤ (1 + δ0) * Y
  hc1l : (R - δ0) * Y ≤ c1
  hD0 : D ≠ 0
  hDsupp : D.primeFactors ⊆ primes l
  hdvd0 : ∀ i, l i ^ m0 i ∣ D
  hm0 : ∀ i, (m0 i : ℝ) ≤ c0 / log (l i)
  hx : ∀ i, v (Fin.castAdd h i) = ((D / l i ^ m0 i : ℕ) : ℤ) * zg i
  hxq : ∀ i, (v (Fin.castAdd h i) : ℚ) = (D : ℚ) * (L : ℚ) * γ i
  hγb : ∀ i, |(γ i : ℝ)| ≤ C2 * exp (-(lc * c0))
  hγclose : ∀ i j, |(γ i : ℝ) - γ j| ≤ 2 * P * exp (-(c0 + ρ * Y))
  hγlat : ∀ i, InLat (L * l i ^ m0 i) (γ i)
  hqu0 : ∀ t, qu t ≠ 0
  hqusupp : ∀ t, (qu t).primeFactors ⊆ primes l
  hy : ∀ t, v (Fin.natAdd s t) = ((L * qu t : ℕ) : ℤ)
  huhi : ∀ t, (v (Fin.natAdd s t) : ℝ) ≤ (D : ℝ) * L * exp (-(c0 + ρ * Y))
  hulo : ∀ t, (D : ℝ) * L * exp (-c1) ≤ (v (Fin.natAdd s t) : ℝ)
  hF : ∀ i j, |((FlF bs θ i j (fun q => (v q : ℚ)) : ℚ) : ℝ)|
    ≤ (D : ℝ) * L * (2 * P * exp (-(c1 + ρ * Y)))
  hne : ∃ i, FlF bs θ i i0 (fun q => (v q : ℚ)) ≠ 0

/-- The point has the type `κ` of sizes. -/
def HasType (S : Finset ℕ) (bs : Fin h → Fin s) (θ : Fin h → ℚ) (μ C9 Y : ℝ)
    (κ : Idx s h → Option ℕ → Option ℤ) (v : Fin (s + h) → ℤ) : Prop :=
  ∀ (q : Idx s h) (pl : Option ℕ), (∀ r, pl = some r → r ∈ S) →
    match κ q pl with
    | none => qform bs θ q (fun j => (v j : ℚ)) = 0
    | some k => qform bs θ q (fun j => (v j : ℚ)) ≠ 0 ∧
        nrm pl (qform bs θ q (fun j => (v j : ℚ))) ≤ exp ((k : ℝ) * μ * Y) ∧
        exp (((k : ℝ) - 1) * μ * Y) ≤ nrm pl (qform bs θ q (fun j => (v j : ℚ))) ∧
        |(k : ℝ) * μ| ≤ C9 + 1

section Step

variable {l : Fin s → ℕ} {L : ℕ} {P C2 lc R δ0 ρ μ C9 Y : ℝ} {bs : Fin h → Fin s}
  {θ : Fin h → ℚ} {i0 : Fin s} {κ : Idx s h → Option ℕ → Option ℤ}

lemma type_zero {S : Finset ℕ} {v : Fin (s + h) → ℤ} (ht : HasType S bs θ μ C9 Y κ v)
    (q : Idx s h) (hk : κ q none = none) : qform bs θ q (fun j => (v j : ℚ)) = 0 := by
  have h1 := ht q none (fun r hr => by simp at hr)
  rw [hk] at h1
  exact h1

lemma type_ne_zero {S : Finset ℕ} {v : Fin (s + h) → ℤ} (ht : HasType S bs θ μ C9 Y κ v)
    (q : Idx s h) (hk : κ q none ≠ none) : qform bs θ q (fun j => (v j : ℚ)) ≠ 0 := by
  have h1 := ht q none (fun r hr => by simp at hr)
  cases hq : κ q none with
  | none => exact absurd hq hk
  | some k =>
    rw [hq] at h1
    exact h1.1

/-- The sizes at a place of a number which is not zero. -/
lemma type_some {S : Finset ℕ} {v : Fin (s + h) → ℤ} (ht : HasType S bs θ μ C9 Y κ v)
    (q : Idx s h) (pl : Option ℕ) (hpl : ∀ r, pl = some r → r ∈ S)
    (hS : ∀ r ∈ S, r.Prime) (hnz : qform bs θ q (fun j => (v j : ℚ)) ≠ 0) :
    ∃ k : ℤ, κ q pl = some k ∧
      nrm pl (qform bs θ q (fun j => (v j : ℚ))) ≤ exp ((k : ℝ) * μ * Y) ∧
      exp (((k : ℝ) - 1) * μ * Y) ≤ nrm pl (qform bs θ q (fun j => (v j : ℚ))) ∧
      |(k : ℝ) * μ| ≤ C9 + 1 := by
  have h1 := ht q pl hpl
  cases hq : κ q pl with
  | none =>
    rw [hq] at h1
    exact absurd h1 hnz
  | some k =>
    rw [hq] at h1
    exact ⟨k, rfl, h1.2⟩

/-- The recorded size of a number at a place. -/
noncomputable def kv (κ : Idx s h → Option ℕ → Option ℤ) (μ : ℝ) (q : Idx s h) (pl : Option ℕ) : ℝ :=
  (((κ q pl).getD 0 : ℤ) : ℝ) * μ

/-- The sum of the recorded sizes of the forms is at most the logarithm of the product, plus the
rounding. -/
lemma sum_kv {S : Finset ℕ} (hS : ∀ r ∈ S, r.Prime) {v : Fin (s + h) → ℤ}
    (ht : HasType S bs θ μ C9 Y κ v) {d : ℕ} (qi : Fin d → Idx s h) (qp : ℕ → Fin d → Idx s h)
    (hnzi : ∀ t, qform bs θ (qi t) (fun j => (v j : ℚ)) ≠ 0)
    (hnzp : ∀ r ∈ S, ∀ t, qform bs θ (qp r t) (fun j => (v j : ℚ)) ≠ 0)
    (X : ℝ) (hX : 0 < X)
    (hprod : (∏ t, nrm none (qform bs θ (qi t) (fun j => (v j : ℚ))))
      * ∏ r ∈ S, ∏ t, nrm (some r) (qform bs θ (qp r t) (fun j => (v j : ℚ))) ≤ X) :
    (∑ t, kv κ μ (qi t) none + ∑ r ∈ S, ∑ t, kv κ μ (qp r t) (some r)) * Y
      ≤ log X + (d : ℝ) * (S.card + 1) * (μ * Y) := by
  classical
  have hone : ∀ (q : Idx s h) (pl : Option ℕ), (∀ r, pl = some r → r ∈ S) →
      qform bs θ q (fun j => (v j : ℚ)) ≠ 0 →
      kv κ μ q pl * Y - μ * Y ≤ log (nrm pl (qform bs θ q (fun j => (v j : ℚ)))) ∧
        0 < nrm pl (qform bs θ q (fun j => (v j : ℚ))) := by
    intro q pl hpl hnz
    obtain ⟨k, hk, _, hlo, _⟩ := type_some ht q pl hpl hS hnz
    have hpos := lt_of_lt_of_le (exp_pos _) hlo
    refine ⟨?_, hpos⟩
    have h1 := (le_log_iff_exp_le hpos).2 hlo
    have e : kv κ μ q pl * Y - μ * Y = ((k : ℝ) - 1) * μ * Y := by
      simp only [kv, hk, Option.getD_some]; ring
    rw [e]
    exact h1
  have hi := fun t => hone (qi t) none (fun r hr => by simp at hr) (hnzi t)
  have hp := fun r (hr : r ∈ S) t => hone (qp r t) (some r)
    (fun r' hr' => by cases hr'; exact hr) (hnzp r hr t)
  set A : ℝ := ∏ t, nrm none (qform bs θ (qi t) (fun j => (v j : ℚ))) with hA
  set Bp : ℕ → ℝ := fun r => ∏ t, nrm (some r) (qform bs θ (qp r t) (fun j => (v j : ℚ))) with hBp
  have hA0 : 0 < A := prod_pos fun t _ => (hi t).2
  have hB0 : ∀ r ∈ S, 0 < Bp r := fun r hr => prod_pos fun t _ => (hp r hr t).2
  have hBprod : 0 < ∏ r ∈ S, Bp r := prod_pos hB0
  have h2 : log A + ∑ r ∈ S, log (Bp r) ≤ log X := by
    rw [← log_prod (fun r hr => (hB0 r hr).ne'), ← log_mul hA0.ne' hBprod.ne']
    exact log_le_log (mul_pos hA0 hBprod) hprod
  have h3 : ∑ t, (kv κ μ (qi t) none * Y - μ * Y) ≤ log A := by
    rw [hA, log_prod (fun t _ => (hi t).2.ne')]
    exact sum_le_sum fun t _ => (hi t).1
  have h4 : ∀ r ∈ S, ∑ t, (kv κ μ (qp r t) (some r) * Y - μ * Y) ≤ log (Bp r) := by
    intro r hr
    simp only [hBp]
    rw [log_prod (fun t _ => (hp r hr t).2.ne')]
    exact sum_le_sum fun t _ => (hp r hr t).1
  have h5 := sum_le_sum h4
  have e1 : ∑ t, (kv κ μ (qi t) none * Y - μ * Y)
      = (∑ t, kv κ μ (qi t) none) * Y - (d : ℝ) * (μ * Y) := by
    rw [sum_sub_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e2 : ∑ r ∈ S, ∑ t, (kv κ μ (qp r t) (some r) * Y - μ * Y)
      = (∑ r ∈ S, ∑ t, kv κ μ (qp r t) (some r)) * Y - (S.card : ℝ) * ((d : ℝ) * (μ * Y)) := by
    have e3 : ∀ r, ∑ t, (kv κ μ (qp r t) (some r) * Y - μ * Y)
        = (∑ t, kv κ μ (qp r t) (some r)) * Y - (d : ℝ) * (μ * Y) := by
      intro r
      rw [sum_sub_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sum_congr rfl fun r _ => e3 r, sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
  have e4 : (∑ t, kv κ μ (qi t) none + ∑ r ∈ S, ∑ t, kv κ μ (qp r t) (some r)) * Y
      = (∑ t, kv κ μ (qi t) none) * Y
        + (∑ r ∈ S, ∑ t, kv κ μ (qp r t) (some r)) * Y := add_mul _ _ _
  rw [e4]
  have e5 : (d : ℝ) * (S.card + 1) * (μ * Y)
      = (d : ℝ) * (μ * Y) + (S.card : ℝ) * ((d : ℝ) * (μ * Y)) := by ring
  rw [e5]
  rw [e1] at h3
  rw [e2] at h5
  linarith

end Step

end TwoPrimesFlag
