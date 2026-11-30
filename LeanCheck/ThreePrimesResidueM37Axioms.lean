import LeanCheck.ThreePrimesResidueM37

/-! Axiom check for `ThreePrimesResidueM37`. -/

#print axioms ThreePrimesResidueM37.exists_four_res
#print axioms ThreePrimesResidueM37.no_character_M37
#print axioms ThreePrimesResidueM37.witness_residue_M37

#check @ThreePrimesResidueM37.witness_residue_M37

open ThreePrimesDensityM13 TwoPrimesEffective in
/-- The case of the article (`dd:thm:residue`): three bases, `V = ⌊12 D² log (5·17²·K·q)⌋`, the
height condition with `9^(V+1)`, and every remainder `c` modulo `q`. -/
example {D q : ℕ} (p : Fin 3 → ℕ) (hp : ∀ j, 2 ≤ p j)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hD : 1 ≤ D) (hq : 1 ≤ q)
    (hqco : ∀ j, Nat.Coprime q (p j)) {K A0 r : ℝ} (hK : 1 ≤ K)
    (hA : ∀ j, 100 * Real.log (p j) ≤ A0)
    (hDA : ∀ j, Real.log (2 * D) ^ 2 ≤ 4 * Real.log (p j) * A0)
    (hAq : Real.log q ≤ A0)
    {V : ℕ} (hV : V = ⌊12 * (D : ℝ) ^ 2 * Real.log (5 * 17 ^ 2 * K * q)⌋₊)
    {X : ℕ} (hX : Real.exp ((9 : ℝ) ^ (V + 1) * A0) ≤ X)
    (W : Finset (Fin 2 → ℤ)) (hW : (X : ℝ) ^ 2 ≤ K * W.card)
    (hbox : ∀ w ∈ W, ∀ i, |w i| ≤ 2 * (X : ℤ))
    (u : (Fin 2 → ℤ) → ℤ) (huX : ∀ w ∈ W, |u w| ≤ (X : ℤ))
    (h0 : ∀ w ∈ W, Small (p 0) r (u w))
    (h1 : ∀ w ∈ W, ∀ i : Fin 2, Small (p i.succ) r (u w - w i))
    (t : Fin 2 → ℤ) (ht : |(t 0 : ℝ)| + |(t 1 : ℝ)| ≤ Real.exp (3 * A0)) (c : ℤ) :
    ∃ k : ℤ, |k| ≤ 8 * (X : ℤ) ∧ (q : ℤ) ∣ k - c ∧ Small (p 0) (4 * (r + 1 / D)) k
      ∧ ∀ i : Fin 2, Small (p i.succ) (4 * (r + 1 / D)) (k - t i) := by
  have hX' : Real.exp (((2 + 1 : ℕ) : ℝ) ^ (2 * (V + 1)) * A0) ≤ X := by
    have e : (((2 + 1 : ℕ)) : ℝ) ^ (2 * (V + 1)) = (9 : ℝ) ^ (V + 1) := by
      rw [pow_mul]; norm_num
    rw [e]; exact hX
  exact ThreePrimesResidueM37.witness_residue_M37 (m := 2) (by norm_num) p hp hco hD hq hqco hK
    hA hDA hAq hV hX' W hW hbox u huX h0 h1 t (by rw [Fin.sum_univ_two]; exact ht) c
