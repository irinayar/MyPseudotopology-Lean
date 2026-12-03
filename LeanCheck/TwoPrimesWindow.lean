import Mathlib

/-!
# TwoPrimes: short relations in windows

For bases `p i ≥ 2` and a height `y ≥ 0` let `P p y i = (p i) ^ ⌊y / log (p i)⌋₊`.  A relation at the
height `y` is an integer vector `r` with `∑ r i * P p y i = 0`.

* `carry_isRelation`, `carry_physical`: a relation at `y` carried to a height `z ≥ y`,
  `r' i = r i * ∏_{k ≠ i} Q k` with `Q k = P p z k / P p y k`, is a relation at `z`, and
  `r' i * P p z i = (∏ k, Q k) * (r i * P p y i)`.
* `carry_bound`: if `|r i| ≤ a * exp (y / (s - 1))`, `z - y ≤ Δ` and every product
  `∏_{k ≠ i} p k` is at most `C`, then `|r' i| ≤ b * exp (z / (s - 1))` with
  `b = a * C * exp (s (s - 2) Δ / (s - 1))`.
* `window_independent`: if relations at heights of the window `[z - Δ, z]`, each at most
  `a * exp (y / (s - 1))`, have linearly independent vectors `(r i * P p y i)`, then there are as
  many linearly independent relations at `z`, each at most `b * exp (z / (s - 1))`.

This is the carrying step and part (a) of the proposition on short relations in windows
(`prop:window`).  Parts (b) and (c) are not formalized here.  Coprimality of the bases is not used.
-/

namespace TwoPrimesWindow

open Finset

variable {s : ℕ}

/-- The largest power of `p i` with logarithm at most `y`, for `y ≥ 0`. -/
noncomputable def P (p : Fin s → ℕ) (y : ℝ) (i : Fin s) : ℕ :=
  p i ^ ⌊y / Real.log (p i)⌋₊

/-- The factor by which the power of `p k` grows from the height `y` to the height `z`. -/
noncomputable def Q (p : Fin s → ℕ) (y z : ℝ) (k : Fin s) : ℕ :=
  p k ^ (⌊z / Real.log (p k)⌋₊ - ⌊y / Real.log (p k)⌋₊)

/-- The relation `r` at the height `y`, carried to the height `z`. -/
noncomputable def carry (p : Fin s → ℕ) (y z : ℝ) (r : Fin s → ℤ) (i : Fin s) : ℤ :=
  r i * ∏ k ∈ univ.erase i, (Q p y z k : ℤ)

lemma log_base_pos {p : Fin s → ℕ} (hp : ∀ i, 2 ≤ p i) (i : Fin s) : 0 < Real.log (p i) := by
  apply Real.log_pos
  have := hp i
  exact_mod_cast this

lemma P_mul_Q {p : Fin s → ℕ} (hp : ∀ i, 2 ≤ p i) {y z : ℝ} (hyz : y ≤ z) (k : Fin s) :
    P p y k * Q p y z k = P p z k := by
  have hl := log_base_pos hp k
  have hfl : ⌊y / Real.log (p k)⌋₊ ≤ ⌊z / Real.log (p k)⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right hyz hl.le)
  unfold P Q
  rw [← pow_add, Nat.add_sub_cancel' hfl]

/-- The vector with the entries `r i * P i` is multiplied by `∏ Q` when `r` is carried. -/
theorem carry_physical {p : Fin s → ℕ} (hp : ∀ i, 2 ≤ p i) {y z : ℝ} (hyz : y ≤ z)
    (r : Fin s → ℤ) (i : Fin s) :
    carry p y z r i * (P p z i : ℤ) = (∏ k, (Q p y z k : ℤ)) * (r i * (P p y i : ℤ)) := by
  have h1 : (P p z i : ℤ) = (P p y i : ℤ) * (Q p y z i : ℤ) := by
    exact_mod_cast (P_mul_Q hp hyz i).symm
  have h2 : (Q p y z i : ℤ) * ∏ k ∈ univ.erase i, (Q p y z k : ℤ) = ∏ k, (Q p y z k : ℤ) :=
    Finset.mul_prod_erase univ (fun k => (Q p y z k : ℤ)) (mem_univ i)
  unfold carry
  rw [h1, ← h2]
  ring

/-- A carried relation is a relation. -/
theorem carry_isRelation {p : Fin s → ℕ} (hp : ∀ i, 2 ≤ p i) {y z : ℝ} (hyz : y ≤ z)
    (r : Fin s → ℤ) (hr : ∑ i, r i * (P p y i : ℤ) = 0) :
    ∑ i, carry p y z r i * (P p z i : ℤ) = 0 := by
  simp_rw [carry_physical hp hyz r]
  rw [← Finset.mul_sum, hr, mul_zero]

lemma Q_le {p : Fin s → ℕ} (hp : ∀ i, 2 ≤ p i) {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) (k : Fin s) :
    (Q p y z k : ℝ) ≤ (p k : ℝ) * Real.exp (z - y) := by
  have hl := log_base_pos hp k
  have hpk : (0 : ℝ) < (p k : ℝ) := by
    have := hp k
    exact_mod_cast (by omega : 0 < p k)
  set n := ⌊z / Real.log (p k)⌋₊ with hn
  set m := ⌊y / Real.log (p k)⌋₊ with hm
  have hfl : m ≤ n := Nat.floor_mono (div_le_div_of_nonneg_right hyz hl.le)
  have h1 : (n : ℝ) ≤ z / Real.log (p k) :=
    Nat.floor_le (div_nonneg (hy.trans hyz) hl.le)
  have h2 : y / Real.log (p k) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have h3 : ((n - m : ℕ) : ℝ) * Real.log (p k) ≤ (z - y) + Real.log (p k) := by
    rw [Nat.cast_sub hfl]
    have e1 : (n : ℝ) * Real.log (p k) ≤ z := (le_div_iff₀ hl).1 h1
    have e2 : y < ((m : ℝ) + 1) * Real.log (p k) := (div_lt_iff₀ hl).1 h2
    nlinarith
  have h4 : (Q p y z k : ℝ) = Real.exp (((n - m : ℕ) : ℝ) * Real.log (p k)) := by
    rw [Real.exp_nat_mul, Real.exp_log hpk]
    unfold Q
    push_cast
    rfl
  rw [h4]
  calc Real.exp (((n - m : ℕ) : ℝ) * Real.log (p k))
      ≤ Real.exp ((z - y) + Real.log (p k)) := Real.exp_le_exp.2 h3
    _ = (p k : ℝ) * Real.exp (z - y) := by
        rw [Real.exp_add, Real.exp_log hpk, mul_comm]

/-- The size of a carried relation. -/
theorem carry_bound {p : Fin s → ℕ} (hp : ∀ i, 2 ≤ p i) (hs : 2 ≤ s) {y z a C Δ : ℝ}
    (hy : 0 ≤ y) (hyz : y ≤ z) (hΔ : z - y ≤ Δ) (ha : 0 ≤ a)
    (hC : ∀ i : Fin s, (∏ k ∈ univ.erase i, (p k : ℝ)) ≤ C)
    (r : Fin s → ℤ) (hr : ∀ i, |(r i : ℝ)| ≤ a * Real.exp (y / ((s : ℝ) - 1))) (i : Fin s) :
    |(carry p y z r i : ℝ)|
      ≤ a * C * Real.exp ((s : ℝ) * ((s : ℝ) - 2) * Δ / ((s : ℝ) - 1))
          * Real.exp (z / ((s : ℝ) - 1)) := by
  have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  have hC0 : 0 ≤ C := le_trans (prod_nonneg fun k _ => Nat.cast_nonneg (p k)) (hC i)
  have hcard : ((univ.erase i : Finset (Fin s)).card : ℝ) = (s : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
  have hprod : (∏ k ∈ univ.erase i, (Q p y z k : ℝ))
      ≤ C * Real.exp (((s : ℝ) - 1) * (z - y)) := by
    calc (∏ k ∈ univ.erase i, (Q p y z k : ℝ))
        ≤ ∏ k ∈ univ.erase i, ((p k : ℝ) * Real.exp (z - y)) :=
          Finset.prod_le_prod₀ (fun k _ => Nat.cast_nonneg _) (fun k _ => Q_le hp hy hyz k)
      _ = (∏ k ∈ univ.erase i, (p k : ℝ)) * Real.exp (z - y) ^ (univ.erase i : Finset (Fin s)).card := by
          rw [prod_mul_distrib, prod_const]
      _ = (∏ k ∈ univ.erase i, (p k : ℝ)) * Real.exp (((s : ℝ) - 1) * (z - y)) := by
          rw [← Real.exp_nat_mul, hcard]
      _ ≤ C * Real.exp (((s : ℝ) - 1) * (z - y)) :=
          mul_le_mul_of_nonneg_right (hC i) (Real.exp_pos _).le
  have hQ0 : (0 : ℝ) ≤ ∏ k ∈ univ.erase i, (Q p y z k : ℝ) :=
    Finset.prod_nonneg fun k _ => Nat.cast_nonneg (Q p y z k)
  have habs : |(carry p y z r i : ℝ)| = |(r i : ℝ)| * ∏ k ∈ univ.erase i, (Q p y z k : ℝ) := by
    have hc : (carry p y z r i : ℝ) = (r i : ℝ) * ∏ k ∈ univ.erase i, (Q p y z k : ℝ) := by
      unfold carry
      push_cast
      ring
    rw [hc, abs_mul, abs_of_nonneg hQ0]
  rw [habs]
  have hexp : y / ((s : ℝ) - 1) + ((s : ℝ) - 1) * (z - y)
      ≤ (s : ℝ) * ((s : ℝ) - 2) * Δ / ((s : ℝ) - 1) + z / ((s : ℝ) - 1) := by
    have e : y / ((s : ℝ) - 1) + ((s : ℝ) - 1) * (z - y)
        = (s : ℝ) * ((s : ℝ) - 2) * (z - y) / ((s : ℝ) - 1) + z / ((s : ℝ) - 1) := by
      field_simp
      ring
    rw [e]
    have hcoef : 0 ≤ (s : ℝ) * ((s : ℝ) - 2) := mul_nonneg (by linarith) (by linarith)
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ hcoef) hs1.le
    linarith
  calc |(r i : ℝ)| * ∏ k ∈ univ.erase i, (Q p y z k : ℝ)
      ≤ (a * Real.exp (y / ((s : ℝ) - 1))) * (C * Real.exp (((s : ℝ) - 1) * (z - y))) :=
        mul_le_mul (hr i) hprod (prod_nonneg fun k _ => Nat.cast_nonneg _)
          (mul_nonneg ha (Real.exp_pos _).le)
    _ = a * C * Real.exp (y / ((s : ℝ) - 1) + ((s : ℝ) - 1) * (z - y)) := by
        rw [Real.exp_add]; ring
    _ ≤ a * C * Real.exp ((s : ℝ) * ((s : ℝ) - 2) * Δ / ((s : ℝ) - 1) + z / ((s : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (mul_nonneg ha hC0)
    _ = a * C * Real.exp ((s : ℝ) * ((s : ℝ) - 2) * Δ / ((s : ℝ) - 1))
          * Real.exp (z / ((s : ℝ) - 1)) := by
        rw [Real.exp_add]; ring

/-- Part (a): independent short relations of a window give as many independent relations at its
right end. -/
theorem window_independent {p : Fin s → ℕ} (hp : ∀ i, 2 ≤ p i) (hs : 2 ≤ s) {ι : Type*}
    {z a C Δ : ℝ} (hz : Δ ≤ z) (ha : 0 ≤ a)
    (hC : ∀ i : Fin s, (∏ k ∈ univ.erase i, (p k : ℝ)) ≤ C)
    (y : ι → ℝ) (hy : ∀ m, y m ∈ Set.Icc (z - Δ) z) (r : ι → Fin s → ℤ)
    (hrel : ∀ m, ∑ i, r m i * (P p (y m) i : ℤ) = 0)
    (hsmall : ∀ m i, |(r m i : ℝ)| ≤ a * Real.exp (y m / ((s : ℝ) - 1)))
    (hind : LinearIndependent ℚ (fun m => fun i => (r m i : ℚ) * (P p (y m) i : ℚ))) :
    ∃ r' : ι → Fin s → ℤ,
      (∀ m, ∑ i, r' m i * (P p z i : ℤ) = 0) ∧
      (∀ m i, |(r' m i : ℝ)|
        ≤ a * C * Real.exp ((s : ℝ) * ((s : ℝ) - 2) * Δ / ((s : ℝ) - 1))
            * Real.exp (z / ((s : ℝ) - 1))) ∧
      LinearIndependent ℚ (fun m => fun i => (r' m i : ℚ)) := by
  have hyz : ∀ m, y m ≤ z := fun m => (hy m).2
  have hy0 : ∀ m, 0 ≤ y m := fun m => le_trans (sub_nonneg.2 hz) (hy m).1
  refine ⟨fun m => carry p (y m) z (r m), fun m => carry_isRelation hp (hyz m) (r m) (hrel m),
    fun m i => ?_, ?_⟩
  · have hd : z - y m ≤ Δ := by have := (hy m).1; linarith
    exact carry_bound hp hs (hy0 m) (hyz m) hd ha hC (r m) (hsmall m) i
  · have hP0 : ∀ i, (P p z i : ℚ) ≠ 0 := by
      intro i
      have : P p z i ≠ 0 := pow_ne_zero _ (by have := hp i; omega)
      exact_mod_cast this
    have hU : ∀ m, (∏ k, (Q p (y m) z k : ℚ)) ≠ 0 := by
      intro m
      refine prod_ne_zero_iff.2 fun k _ => ?_
      have : Q p (y m) z k ≠ 0 := pow_ne_zero _ (by have := hp k; omega)
      exact_mod_cast this
    -- scale the vectors by the non-zero numbers `∏ Q`
    have h1 : LinearIndependent ℚ (fun m => (∏ k, (Q p (y m) z k : ℚ)) •
        (fun i => (r m i : ℚ) * (P p (y m) i : ℚ))) :=
      hind.units_smul (fun m => Units.mk0 _ (hU m))
    -- the diagonal map `v ↦ (P i * v i)` sends the carried relations to these vectors
    let D : (Fin s → ℚ) →ₗ[ℚ] (Fin s → ℚ) :=
      { toFun := fun v i => (P p z i : ℚ) * v i
        map_add' := fun u v => by funext i; simp [mul_add]
        map_smul' := fun c v => by funext i; simp [mul_left_comm] }
    have h2 : D ∘ (fun m => fun i => (carry p (y m) z (r m) i : ℚ))
        = fun m => (∏ k, (Q p (y m) z k : ℚ)) •
            (fun i => (r m i : ℚ) * (P p (y m) i : ℚ)) := by
      funext m i
      have h := carry_physical hp (hyz m) (r m) i
      have hq : (carry p (y m) z (r m) i : ℚ) * (P p z i : ℚ)
          = (∏ k, (Q p (y m) z k : ℚ)) * ((r m i : ℚ) * (P p (y m) i : ℚ)) := by
        exact_mod_cast h
      show (P p z i : ℚ) * (carry p (y m) z (r m) i : ℚ) = _
      rw [mul_comm, hq]
      simp
    exact LinearIndependent.of_comp D (h2 ▸ h1)

end TwoPrimesWindow
