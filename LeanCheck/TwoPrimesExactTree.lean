import LeanCheck.TwoPrimesExactRatio

/-!
# TwoPrimes: the tree side of the exact ratio

No theorem is assumed as a hypothesis.

* `one_lt_of_costLe`: a tree of merges whose bases have no common prime has a node number above `1`.
* `never_empty_at`: along such a tree with node numbers at most `R`, no non-integer has arbitrarily late
  empty intervals `(Y, R Y]`.
* `split_le`: if the bases are divided into two sets, each with a common prime, every such tree has
  `R >= lam A + lam B`.
* `products_exact`: for pairwise coprime `q 0 < q 1 < ... < q last` and the bases `prod_(j != i) q j`
  there are a tree with node numbers at most `1 + log (q last) / log (p 0)` and a split with exactly this
  value of `lam A + lam B`.
-/

namespace TwoPrimesExactTree

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

variable {s : ℕ}

lemma leaves_nonempty : ∀ U : TwoPrimesNoCommonPrime.Tree s, ∃ i, i ∈ U.leaves := fun U => by
  induction U with
  | leaf i => exact ⟨i, by rw [TwoPrimesNoCommonPrime.Tree.leaves, mem_singleton]⟩
  | node A B ihA _ =>
    obtain ⟨i, hi⟩ := ihA
    exact ⟨i, by rw [TwoPrimesNoCommonPrime.Tree.leaves, mem_union]; exact Or.inl hi⟩

lemma expo_nonneg (l : Fin s → ℕ) (r : ℕ) : ∀ U : TwoPrimesNoCommonPrime.Tree s, 0 ≤ U.expo l r
  | .leaf _ => div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  | .node A B => le_min (expo_nonneg l r A) (expo_nonneg l r B)

/-- The numbers `v_r(l i) / log (l i)` weighted by `log r` add up to `1`. -/
lemma sum_leaf {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) (i : Fin s) :
    ∑ r ∈ primes l, (TwoPrimesNoCommonPrime.Tree.leaf i).expo l r * log r = 1 := by
  have hprod : (∏ i, l i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by have := hl i; omega
  have hL : 0 < log (l i) := log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
  have hsupp : (l i).factorization.support ⊆ primes l := by
    rw [Nat.support_factorization]
    exact Nat.primeFactors_mono (dvd_prod_of_mem l (mem_univ i)) hprod
  have h2 := log_nat_eq_sum_factorization (l i)
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun r _ => by simp)] at h2
  simp only [TwoPrimesNoCommonPrime.Tree.expo, div_mul_eq_mul_div]
  rw [← sum_div, ← h2, div_self hL.ne']

/-- A tree with node numbers at most `1` has the same numbers at all its leaves. -/
lemma expo_const {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) {R : ℝ} (hR : R ≤ 1) :
    ∀ U : TwoPrimesNoCommonPrime.Tree s, U.CostLe l R → ∀ i ∈ U.leaves, ∀ r ∈ primes l,
      (TwoPrimesNoCommonPrime.Tree.leaf i).expo l r = U.expo l r := by
  intro U
  induction U with
  | leaf j =>
    intro _ i hi r _
    rw [TwoPrimesNoCommonPrime.Tree.leaves, mem_singleton] at hi
    rw [hi]
  | node A B ihA ihB =>
    intro hc i hi r hr
    obtain ⟨a, ha⟩ := leaves_nonempty A
    obtain ⟨b, hb⟩ := leaves_nonempty B
    have hA := ihA hc.1
    have hB := ihB hc.2.1
    have sA : ∑ r ∈ primes l, A.expo l r * log r = 1 := by
      rw [← sum_leaf hl a]
      exact sum_congr rfl fun r hr => by rw [hA a ha r hr]
    have sB : ∑ r ∈ primes l, B.expo l r * log r = 1 := by
      rw [← sum_leaf hl b]
      exact sum_congr rfl fun r hr => by rw [hB b hb r hr]
    have hrho : ∑ r ∈ primes l, max (A.expo l r) (B.expo l r) * log r ≤ 1 := le_trans hc.2.2 hR
    have hlog : ∀ r ∈ primes l, 0 < log (r : ℝ) := fun r hr =>
      log_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).one_lt)
    have key : ∀ V : TwoPrimesNoCommonPrime.Tree s, (∀ r, V.expo l r ≤ max (A.expo l r) (B.expo l r)) →
        ∑ r ∈ primes l, V.expo l r * log r = 1 →
        ∀ r ∈ primes l, V.expo l r = max (A.expo l r) (B.expo l r) := by
      intro V hV sV r hr
      have hnn : ∀ r ∈ primes l,
          0 ≤ max (A.expo l r) (B.expo l r) * log r - V.expo l r * log r := fun r hr =>
        sub_nonneg.2 (mul_le_mul_of_nonneg_right (hV r) (hlog r hr).le)
      have hsum : ∑ r ∈ primes l,
          (max (A.expo l r) (B.expo l r) * log r - V.expo l r * log r) = 0 := by
        refine le_antisymm ?_ (sum_nonneg hnn)
        rw [sum_sub_distrib, sV]
        linarith
      have h0 := (sum_eq_zero_iff_of_nonneg hnn).1 hsum r hr
      have h1 : V.expo l r * log r = max (A.expo l r) (B.expo l r) * log r := by linarith
      exact mul_right_cancel₀ (hlog r hr).ne' h1
    have eA := key A (fun r => le_max_left _ _) sA r hr
    have eB := key B (fun r => le_max_right _ _) sB r hr
    have heq : A.expo l r = B.expo l r := by rw [eA, ← eB]
    have hnode : (TwoPrimesNoCommonPrime.Tree.node A B).expo l r = A.expo l r := by
      change min (A.expo l r) (B.expo l r) = A.expo l r
      rw [← heq, min_self]
    rw [hnode]
    rw [TwoPrimesNoCommonPrime.Tree.leaves, mem_union] at hi
    rcases hi with h | h
    · exact hA i h r hr
    · rw [heq]; exact hB i h r hr

/-- A tree whose bases have no common prime has node numbers above `1`. -/
lemma one_lt_of_costLe {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) (T : TwoPrimesNoCommonPrime.Tree s) (hG : T.gcdOf l = 1) {R : ℝ}
    (hR : T.CostLe l R) : 1 < R := by
  by_contra hcon
  rw [not_lt] at hcon
  have h := expo_const hl hcon T hR
  obtain ⟨i0, hi0⟩ := leaves_nonempty T
  obtain ⟨r, hr, hdvd⟩ := Nat.exists_prime_and_dvd (show l i0 ≠ 1 by have := hl i0; omega)
  have hmem := prime_mem_primes hl hr hdvd
  have hpos : 0 < (TwoPrimesNoCommonPrime.Tree.leaf i0).expo l r := by
    have hL : 0 < log (l i0) := log_pos (by exact_mod_cast (show 1 < l i0 by have := hl i0; omega))
    have h1 : 0 < (l i0).factorization r :=
      hr.factorization_pos_of_dvd (by have := hl i0; omega) hdvd
    exact div_pos (by exact_mod_cast h1) hL
  have hall : ∀ i ∈ T.leaves, r ∣ l i := by
    intro i hi
    have h2 : 0 < (TwoPrimesNoCommonPrime.Tree.leaf i).expo l r := by rw [h i hi r hmem, ← h i0 hi0 r hmem]; exact hpos
    by_contra hn
    simp only [TwoPrimesNoCommonPrime.Tree.expo, Nat.factorization_eq_zero_of_not_dvd hn, Nat.cast_zero, zero_div,
      lt_self_iff_false] at h2
  have h3 := dvd_gcdOf T hall
  rw [hG] at h3
  exact hr.one_lt.ne' (Nat.dvd_one.1 h3)

/-- If the digits vanish after the place `n` up to the place `M`, the truncation does not change. -/
lemma floor_of_zero {l n M : ℕ} {ξ : ℝ} (h : n ≤ M) (hz : ∀ k, n < k → k ≤ M → digit l ξ k = 0) :
    ⌊ξ * (l : ℝ) ^ M⌋ = (l : ℤ) ^ (M - n) * ⌊ξ * (l : ℝ) ^ n⌋ := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    have h1 := hz (M + 1) (by omega) le_rfl
    unfold digit at h1
    rw [Nat.add_sub_cancel, sub_eq_zero] at h1
    rw [h1, ih (fun k hk hkM => hz k hk (by omega))]
    have e : M + 1 - n = M - n + 1 := by omega
    rw [e, pow_succ]
    ring

/-- **At the ratio** of a tree no non-integer has arbitrarily late empty intervals. -/
theorem never_empty_at (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (T : TwoPrimesNoCommonPrime.Tree s) (hG : T.gcdOf l = 1) (R : ℝ)
    (hR : T.CostLe l R) (ξ : ℝ) (hξ : ∀ z : ℤ, ξ ≠ z) :
    ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ¬ Empty l ξ Y (R * Y) := by
  have hR1 : 1 < R := one_lt_of_costLe hl T hG hR
  have hθ : 0 < Int.fract ξ := Int.fract_pos.2 (hξ _)
  set P : ℝ := ∑ t, (l t : ℝ) with hP
  have hlP : ∀ i, (l i : ℝ) ≤ P := fun i =>
    single_le_sum (f := fun t => (l t : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
  refine ⟨max (max (log P / (R - 1)) (-log (Int.fract ξ))) 0, fun Y hY hempty => ?_⟩
  have hY0 : 0 ≤ Y := le_trans (le_max_right _ _) hY
  have hYP : log P ≤ (R - 1) * Y := by
    have h1 : log P / (R - 1) ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY
    rw [div_le_iff₀ (by linarith)] at h1
    linarith
  have hYθ : -log (Int.fract ξ) ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY
  set n : Fin s → ℕ := fun i => ⌊Y / log (l i)⌋₊ with hn
  have hlog : ∀ i, 0 < log (l i) := fun i =>
    log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
  have kspec : ∀ i, (n i : ℝ) * log (l i) ≤ Y := by
    intro i
    have h1 : (n i : ℝ) ≤ Y / log (l i) := Nat.floor_le (div_nonneg hY0 (hlog i).le)
    rwa [le_div_iff₀ (hlog i)] at h1
  set α : Fin s → ℚ := fun i => (⌊ξ * (l i : ℝ) ^ n i⌋ : ℚ) / (l i : ℚ) ^ n i with hα
  have hαlat : ∀ i, InLat (l i ^ n i) (α i) := by
    intro i
    refine ⟨⌊ξ * (l i : ℝ) ^ n i⌋, ?_⟩
    have h0 : (l i : ℚ) ^ n i ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show l i ≠ 0 by have := hl i; omega))
    rw [hα, Nat.cast_pow, div_mul_cancel₀ _ h0]
  have hclose : ∀ i, 0 ≤ ξ - (α i : ℝ) ∧ ξ - (α i : ℝ) < exp (-(R * Y)) := by
    intro i
    have hlR : (2 : ℝ) ≤ l i := by exact_mod_cast hl i
    have hl0 : (0 : ℝ) < l i := by linarith
    set M : ℕ := ⌊R * Y / log (l i)⌋₊ with hM
    have hRY : 0 ≤ R * Y := mul_nonneg (by linarith) hY0
    have hMle : (M : ℝ) * log (l i) ≤ R * Y := by
      have h1 : (M : ℝ) ≤ R * Y / log (l i) := Nat.floor_le (div_nonneg hRY (hlog i).le)
      rwa [le_div_iff₀ (hlog i)] at h1
    have hMlt : R * Y < ((M : ℝ) + 1) * log (l i) := by
      have h1 : R * Y / log (l i) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
      rwa [div_lt_iff₀ (hlog i)] at h1
    have hstep : n i + 1 ≤ M := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ (hlog i), Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have h1 : log (l i) ≤ log P := log_le_log hl0 (hlP i)
      have h2 := kspec i
      have e : (R - 1) * Y = R * Y - Y := by ring
      linarith
    have hz : ∀ k, n i < k → k ≤ M + 1 → digit (l i) ξ k = 0 := by
      intro k hk hkM
      have hpos : ∀ k, n i < k → k ≤ M → Y < (k : ℝ) * log (l i) ∧ (k : ℝ) * log (l i) ≤ R * Y := by
        intro k hk hkM
        constructor
        · have h1 : Y / log (l i) < (n i : ℝ) + 1 := Nat.lt_floor_add_one _
          rw [div_lt_iff₀ (hlog i)] at h1
          have h2 : (n i : ℝ) + 1 ≤ k := by exact_mod_cast hk
          exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right h2 (hlog i).le)
        · have h2 : (k : ℝ) ≤ M := by exact_mod_cast hkM
          exact le_trans (mul_le_mul_of_nonneg_right h2 (hlog i).le) hMle
      rcases Nat.lt_or_ge M k with h | h
      · have e : k = M + 1 := by omega
        obtain ⟨h1, h2⟩ := hpos M (by omega) le_rfl
        rw [e]; exact (hempty i M h1 h2).2
      · obtain ⟨h1, h2⟩ := hpos k hk h
        exact (hempty i k h1 h2).1
    have hfl := floor_of_zero (l := l i) (n := n i) (M := M + 1) (ξ := ξ) (by omega) hz
    have hpn : (0 : ℝ) < (l i : ℝ) ^ n i := pow_pos hl0 _
    have hpM : (0 : ℝ) < (l i : ℝ) ^ (M + 1) := pow_pos hl0 _
    have hαR : (α i : ℝ) = (⌊ξ * (l i : ℝ) ^ n i⌋ : ℝ) / (l i : ℝ) ^ n i := by
      rw [hα]; push_cast; rfl
    have hαM : (α i : ℝ) = (⌊ξ * (l i : ℝ) ^ (M + 1)⌋ : ℝ) / (l i : ℝ) ^ (M + 1) := by
      rw [hαR, hfl]
      have e : (l i : ℝ) ^ (M + 1) = (l i : ℝ) ^ (M + 1 - n i) * (l i : ℝ) ^ n i := by
        rw [← pow_add]; congr 1; omega
      push_cast
      rw [e, mul_div_mul_left _ _ (pow_ne_zero _ hl0.ne')]
    have h1 := Int.floor_le (ξ * (l i : ℝ) ^ (M + 1))
    have h2 := Int.lt_floor_add_one (ξ * (l i : ℝ) ^ (M + 1))
    constructor
    · rw [hαM, sub_nonneg, div_le_iff₀ hpM]; exact h1
    · have h3 : ξ - (α i : ℝ) < ((l i : ℝ) ^ (M + 1))⁻¹ := by
        have h4 : ξ < (α i : ℝ) + ((l i : ℝ) ^ (M + 1))⁻¹ := by
          have e : (α i : ℝ) + ((l i : ℝ) ^ (M + 1))⁻¹
              = ((⌊ξ * (l i : ℝ) ^ (M + 1)⌋ : ℝ) + 1) / (l i : ℝ) ^ (M + 1) := by
            rw [hαM]; field_simp
          rw [e, lt_div_iff₀ hpM]; exact h2
        linarith
      refine lt_of_lt_of_le h3 ?_
      have e : (l i : ℝ) ^ (M + 1) = exp (((M : ℝ) + 1) * log (l i)) := by
        conv_lhs => rw [← exp_log hl0]
        rw [← exp_nat_mul]
        push_cast
        ring_nf
      rw [e, ← exp_neg]
      exact exp_le_exp.2 (neg_le_neg hMlt.le)
  have hne : ∀ i : Fin s, l i ^ n i ≠ 0 := fun i => pow_ne_zero _ (by have := hl i; omega)
  have hmerge : ∀ U : TwoPrimesNoCommonPrime.Tree s, U.CostLe l R →
      ∃ β : ℚ, (∀ i ∈ U.leaves, α i = β) ∧ InLat (U.gcdOf (fun i => l i ^ n i)) β ∧
        0 ≤ ξ - (β : ℝ) ∧ ξ - (β : ℝ) < exp (-(R * Y)) := by
    intro U
    induction U with
    | leaf i =>
      intro _
      refine ⟨α i, fun j hj => ?_, hαlat i, hclose i⟩
      rw [TwoPrimesNoCommonPrime.Tree.leaves, mem_singleton] at hj
      rw [hj]
    | node A B ihA ihB =>
      intro hcost
      obtain ⟨a, ha1, ha2, ha3, ha4⟩ := ihA hcost.1
      obtain ⟨b, hb1, hb2, hb3, hb4⟩ := ihB hcost.2.1
      set ga := A.gcdOf (fun i => l i ^ n i) with hga
      set gb := B.gcdOf (fun i => l i ^ n i) with hgb
      have hga0 : ga ≠ 0 := gcdOf_ne_zero hne A
      have hgb0 : gb ≠ 0 := gcdOf_ne_zero hne B
      have hab : a = b := by
        by_contra hab
        have hm0 : Nat.lcm ga gb ≠ 0 := Nat.lcm_ne_zero hga0 hgb0
        have hlat : InLat (Nat.lcm ga gb) (a - b) :=
          InLat.sub (ha2.mono (Nat.dvd_lcm_left _ _)) (hb2.mono (Nat.dvd_lcm_right _ _))
        have h1 := hlat.one_le (sub_ne_zero.2 hab) hm0
        have hmpos : (0 : ℝ) < Nat.lcm ga gb := by exact_mod_cast Nat.pos_of_ne_zero hm0
        have hm : (Nat.lcm ga gb : ℝ) ≤ exp (R * Y) := by
          have h2 := le_trans (log_lcm_le hl n hY0 kspec A B)
            (mul_le_mul_of_nonneg_right hcost.2.2 hY0)
          rw [← exp_log hmpos]
          exact exp_le_exp.2 h2
        have hd : |((a - b : ℚ) : ℝ)| < exp (-(R * Y)) := by
          rw [Rat.cast_sub, abs_lt]
          constructor <;> linarith
        have h3 : |((a - b : ℚ) : ℝ)| * (Nat.lcm ga gb : ℝ) < 1 := by
          refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hd hmpos) ?_
          refine le_trans (mul_le_mul_of_nonneg_left hm (exp_pos _).le) ?_
          rw [← exp_add, neg_add_cancel, exp_zero]
        exact absurd h1 (not_le.2 h3)
      subst hab
      refine ⟨a, fun i hi => ?_, ?_, ha3, ha4⟩
      · rw [TwoPrimesNoCommonPrime.Tree.leaves, mem_union] at hi
        rcases hi with h | h
        · exact ha1 i h
        · exact hb1 i h
      · have h4 := InLat.gcd (L := 1) (a := ga) (b := gb) (x := a) (by rwa [one_mul]) (by rwa [one_mul])
        rw [one_mul] at h4
        exact h4
  obtain ⟨β, -, hlat, h0, h1⟩ := hmerge T hR
  rw [gcdOf_pow n T hG] at hlat
  obtain ⟨z, hz⟩ := hlat
  rw [Nat.cast_one, mul_one] at hz
  have hβ : (β : ℝ) = (z : ℝ) := by exact_mod_cast hz
  rw [hβ] at h0 h1
  have h2 : exp (-(R * Y)) ≤ Int.fract ξ := by
    have h3 : -(R * Y) ≤ log (Int.fract ξ) := by
      have h4 : Y ≤ R * Y := le_mul_of_one_le_left hY0 hR1.le
      linarith
    have h5 := exp_le_exp.2 h3
    rwa [exp_log hθ] at h5
  have h6 : exp (-(R * Y)) ≤ 1 := le_trans h2 (Int.fract_lt_one ξ).le
  have hfl : ⌊ξ⌋ = z := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  have h7 : Int.fract ξ = ξ - (z : ℝ) := by rw [← Int.self_sub_floor, hfl]
  linarith

/-! ## Every split is below every tree -/

lemma expoF_le_expo {l : Fin s → ℕ} (A : Finset (Fin s)) (hA : A.Nonempty) (r : ℕ) :
    ∀ U : TwoPrimesNoCommonPrime.Tree s, U.leaves ⊆ A → expoF l A hA r ≤ U.expo l r
  | .leaf i, h => inf'_le (fun i => ((l i).factorization r : ℝ) / log (l i))
      (h (by rw [TwoPrimesNoCommonPrime.Tree.leaves, mem_singleton]))
  | .node C D, h => le_min
      (expoF_le_expo A hA r C fun i hi => h (by rw [TwoPrimesNoCommonPrime.Tree.leaves, mem_union]; exact Or.inl hi))
      (expoF_le_expo A hA r D fun i hi => h (by rw [TwoPrimesNoCommonPrime.Tree.leaves, mem_union]; exact Or.inr hi))

/-- **Every split is below every tree.** -/
theorem split_le (l : Fin s → ℕ) (_hl : ∀ t, 2 ≤ l t) (hco : ∀ r : ℕ, r.Prime → ∃ i, ¬ r ∣ l i)
    (A B : Finset (Fin s)) (hA : A.Nonempty) (hB : B.Nonempty) (hAB : A ∪ B = univ)
    {rA rB : ℕ} (hrA : rA.Prime) (hdA : ∀ i ∈ A, rA ∣ l i) (hrB : rB.Prime) (hdB : ∀ i ∈ B, rB ∣ l i)
    (T : TwoPrimesNoCommonPrime.Tree s) (hG : T.gcdOf l = 1) (R : ℝ) (hR : T.CostLe l R) :
    lam l A hA + lam l B hB ≤ R := by
  have hmem : ∀ i, i ∈ A ∨ i ∈ B := fun i => by
    have h : i ∈ A ∪ B := by rw [hAB]; exact mem_univ i
    exact mem_union.1 h
  -- disjoint supports
  have hdisj : ∀ r ∈ primes l, expoF l A hA r = 0 ∨ expoF l B hB r = 0 := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have key : ∀ (C : Finset (Fin s)) (hC : C.Nonempty), expoF l C hC r ≠ 0 → ∀ i ∈ C, r ∣ l i := by
      intro C hC h0 i hi
      by_contra hn
      refine h0 (le_antisymm ?_ (expoF_nonneg C hC r))
      refine le_trans (inf'_le (fun i => ((l i).factorization r : ℝ) / log (l i)) hi) ?_
      rw [Nat.factorization_eq_zero_of_not_dvd hn, Nat.cast_zero, zero_div]
    by_contra h
    rw [not_or] at h
    obtain ⟨i, hi⟩ := hco r hrp
    rcases hmem i with h1 | h1
    · exact hi (key A hA h.1 i h1)
    · exact hi (key B hB h.2 i h1)
  have hnode : ∀ C D : TwoPrimesNoCommonPrime.Tree s, (∀ r, expoF l A hA r ≤ C.expo l r) → (∀ r, expoF l B hB r ≤ D.expo l r) →
      lam l A hA + lam l B hB ≤ rho l C D ∧ lam l A hA + lam l B hB ≤ rho l D C := by
    intro C D hC hD
    have h1 : lam l A hA + lam l B hB ≤ rho l C D := by
      rw [lam, lam, rho, ← sum_add_distrib]
      refine sum_le_sum fun r hr => ?_
      have hlog : 0 ≤ log (r : ℝ) := log_natCast_nonneg r
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ hlog
      rcases hdisj r hr with h | h
      · rw [h, zero_add]; exact le_trans (hD r) (le_max_right _ _)
      · rw [h, add_zero]; exact le_trans (hC r) (le_max_left _ _)
    refine ⟨h1, le_trans h1 (le_of_eq ?_)⟩
    rw [rho, rho]
    exact sum_congr rfl fun r _ => by rw [max_comm]
  have main : ∀ U : TwoPrimesNoCommonPrime.Tree s, U.CostLe l R → (∃ i ∈ U.leaves, i ∉ A) → (∃ i ∈ U.leaves, i ∉ B) →
      lam l A hA + lam l B hB ≤ R := by
    intro U
    induction U with
    | leaf j =>
      intro _ h1 h2
      obtain ⟨i, hi, hiA⟩ := h1
      obtain ⟨k, hk, hkB⟩ := h2
      rw [TwoPrimesNoCommonPrime.Tree.leaves, mem_singleton] at hi hk
      rw [hi] at hiA
      rw [hk] at hkB
      rcases hmem j with h | h
      · exact absurd h hiA
      · exact absurd h hkB
    | node C D ihC ihD =>
      intro hc h1 h2
      by_cases hCm : (∃ i ∈ C.leaves, i ∉ A) ∧ (∃ i ∈ C.leaves, i ∉ B)
      · exact ihC hc.1 hCm.1 hCm.2
      by_cases hDm : (∃ i ∈ D.leaves, i ∉ A) ∧ (∃ i ∈ D.leaves, i ∉ B)
      · exact ihD hc.2.1 hDm.1 hDm.2
      have side : ∀ E : TwoPrimesNoCommonPrime.Tree s, ¬ ((∃ i ∈ E.leaves, i ∉ A) ∧ (∃ i ∈ E.leaves, i ∉ B)) →
          E.leaves ⊆ A ∨ E.leaves ⊆ B := by
        intro E h
        rcases not_and_or.1 h with h | h
        · exact Or.inl fun i hi => by
            by_contra hn
            exact h ⟨i, hi, hn⟩
        · exact Or.inr fun i hi => by
            by_contra hn
            exact h ⟨i, hi, hn⟩
      have un : ∀ i ∈ (TwoPrimesNoCommonPrime.Tree.node C D).leaves, i ∈ C.leaves ∨ i ∈ D.leaves := fun i hi => by
        rwa [TwoPrimesNoCommonPrime.Tree.leaves, mem_union] at hi
      rcases side C hCm with hC | hC <;> rcases side D hDm with hD | hD
      · obtain ⟨i, hi, hn⟩ := h1
        rcases un i hi with h | h
        · exact absurd (hC h) hn
        · exact absurd (hD h) hn
      · exact le_trans (hnode C D (fun r => expoF_le_expo A hA r C hC)
          (fun r => expoF_le_expo B hB r D hD)).1 hc.2.2
      · exact le_trans (hnode D C (fun r => expoF_le_expo A hA r D hD)
          (fun r => expoF_le_expo B hB r C hC)).2 hc.2.2
      · obtain ⟨i, hi, hn⟩ := h2
        rcases un i hi with h | h
        · exact absurd (hC h) hn
        · exact absurd (hD h) hn
  have out : ∀ (C : Finset (Fin s)) (r : ℕ), r.Prime → (∀ i ∈ C, r ∣ l i) → ∃ i ∈ T.leaves, i ∉ C := by
    intro C r hr hC
    by_contra h
    push Not at h
    have h1 := dvd_gcdOf T fun i hi => hC i (h i hi)
    rw [hG] at h1
    exact hr.one_lt.ne' (Nat.dvd_one.1 h1)
  exact main T hR (out A rA hrA hdA) (out B rB hrB hdB)

/-! ## Products of all but one of pairwise coprime numbers -/

/-- The tree which joins the bases `0, 1, ..., m` one at a time. -/
def chain (n : ℕ) : (m : ℕ) → m < n + 1 → TwoPrimesNoCommonPrime.Tree (n + 1)
  | 0, h => .leaf ⟨0, h⟩
  | m + 1, h => .node (chain n m (by omega)) (.leaf ⟨m + 1, h⟩)

/-- **Products.**  `q` increases and its values are pairwise coprime; the base `p i` is the product of the
other values.  A tree attains `1 + log (q last) / log (p 0)`, and so does a split. -/
theorem products_exact (n : ℕ) (hn : 1 ≤ n) (q p : Fin (n + 1) → ℕ) (hq : ∀ j, 2 ≤ q j)
    (hmono : StrictMono q) (hco : Pairwise fun a b => Nat.Coprime (q a) (q b))
    (hp : ∀ i, p i = ∏ j ∈ univ.erase i, q j) :
    (∀ i, 2 ≤ p i) ∧ (∀ r : ℕ, r.Prime → ∃ i, ¬ r ∣ p i) ∧
    ∃ T : TwoPrimesNoCommonPrime.Tree (n + 1), T.gcdOf p = 1 ∧ T.CostLe p (1 + log (q (Fin.last n)) / log (p 0)) ∧
      ∃ (A B : Finset (Fin (n + 1))) (hA : A.Nonempty) (hB : B.Nonempty), A ∪ B = univ ∧
        (∃ r : ℕ, r.Prime ∧ ∀ i ∈ A, r ∣ p i) ∧ (∃ r : ℕ, r.Prime ∧ ∀ i ∈ B, r ∣ p i) ∧
        lam p A hA + lam p B hB = 1 + log (q (Fin.last n)) / log (p 0) := by
  have hq0 : ∀ j, q j ≠ 0 := fun j => by have := hq j; omega
  have hdvdp : ∀ i j : Fin (n + 1), j ≠ i → q j ∣ p i := fun i j h => by
    rw [hp i]
    exact dvd_prod_of_mem q (mem_erase.2 ⟨h, mem_univ j⟩)
  have hp2 : ∀ i, 2 ≤ p i := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j ≠ i := by
      have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
      exact exists_ne i
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero (by
      rw [hp i]; exact Finset.prod_ne_zero_iff.2 fun j _ => hq0 j)) (hdvdp i j hj)
    exact le_trans (hq j) h1
  have hp0 : ∀ i, p i ≠ 0 := fun i => by have := hp2 i; omega
  -- a prime divides at most one value of `q`
  have honly : ∀ r : ℕ, r.Prime → ∀ j k, r ∣ q j → r ∣ q k → j = k := by
    intro r hr j k hj hk
    by_contra hne
    have h1 := Nat.dvd_gcd hj hk
    rw [(hco hne).gcd_eq_one] at h1
    exact hr.one_lt.ne' (Nat.dvd_one.1 h1)
  have hfac : ∀ r : ℕ, r.Prime → ∀ i j, r ∣ q j →
      (p i).factorization r = if j = i then 0 else (q j).factorization r := by
    intro r hr i j hj
    have h1 : (p i).factorization r = ∑ k ∈ univ.erase i, (q k).factorization r := by
      rw [hp i, Nat.factorization_prod_apply (fun k _ => hq0 k)]
    have h2 : ∀ k ∈ univ.erase i, k ≠ j → (q k).factorization r = 0 := fun k _ hk =>
      Nat.factorization_eq_zero_of_not_dvd fun h => hk (honly r hr k j h hj)
    rw [h1]
    split_ifs with h
    · refine sum_eq_zero fun k hk => h2 k hk ?_
      rw [h]; exact (mem_erase.1 hk).1
    · exact sum_eq_single_of_mem j (mem_erase.2 ⟨h, mem_univ j⟩) h2
  have hnodiv : ∀ r : ℕ, r.Prime → ∃ i, ¬ r ∣ p i := by
    intro r hr
    by_cases h : ∃ j, r ∣ q j
    · obtain ⟨j, hj⟩ := h
      refine ⟨j, fun hd => ?_⟩
      have h1 := hr.factorization_pos_of_dvd (hp0 j) hd
      rw [hfac r hr j j hj, ite_eq_left rfl] at h1
      exact lt_irrefl _ h1
    · refine ⟨0, fun hd => ?_⟩
      rw [hp 0] at hd
      obtain ⟨j, -, hj⟩ := (Nat.prime_iff.1 hr).exists_mem_finset_dvd hd
      exact h ⟨j, hj⟩
  have hlogp : ∀ i, 0 < log (p i) := fun i =>
    log_pos (by exact_mod_cast (show 1 < p i by have := hp2 i; omega))
  -- `p 0` is the largest base
  have hprodq : ∀ i, p i * q i = ∏ j, q j := fun i => by
    rw [hp i, mul_comm]; exact mul_prod_erase univ q (mem_univ i)
  have hp0max : ∀ i, p i ≤ p 0 := by
    intro i
    have h1 : q 0 ≤ q i := hmono.monotone (Fin.zero_le i)
    have h2 : p i * q 0 ≤ p 0 * q 0 := by
      refine le_trans (Nat.mul_le_mul_left _ h1) ?_
      rw [hprodq i, hprodq 0]
    exact Nat.le_of_mul_le_mul_right h2 (by have := hq 0; omega)
  -- the primes of all the bases, sorted by the value of `q` they divide
  have hsplitsum : ∀ f : ℕ → ℝ, (∀ r ∈ primes p, f r ≠ 0 → ∃ j, r ∣ q j) →
      ∑ r ∈ primes p, f r = ∑ j, ∑ r ∈ (q j).primeFactors, f r := by
    intro f hf
    have hsub : ∀ j, (q j).primeFactors ⊆ primes p := by
      intro j r hr
      rw [Nat.mem_primeFactors] at hr
      obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), j ≠ i := by
        have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
        obtain ⟨i, hi⟩ := exists_ne j
        exact ⟨i, hi.symm⟩
      exact prime_mem_primes hp2 hr.1 (hr.2.1.trans (hdvdp i j hi))
    have hdisj : (↑(univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))).PairwiseDisjoint
        fun j => (q j).primeFactors := by
      intro a _ b _ hab
      exact (hco hab).disjoint_primeFactors
    rw [← sum_biUnion hdisj]
    refine (sum_subset (fun r hr => ?_) fun r hr hnot => ?_).symm
    · obtain ⟨j, -, hj⟩ := mem_biUnion.1 hr
      exact hsub j hj
    · by_contra h0
      obtain ⟨j, hj⟩ := hf r hr h0
      refine hnot (mem_biUnion.2 ⟨j, mem_univ j, ?_⟩)
      exact Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hr, hj, hq0 j⟩
  have hlogq : ∀ j, ∑ r ∈ (q j).primeFactors, ((q j).factorization r : ℝ) * log r = log (q j) := by
    intro j
    rw [log_nat_eq_sum_factorization (q j), Finsupp.sum, Nat.support_factorization]
  have hsumq : ∀ i : Fin (n + 1), ∑ j ∈ univ.erase i, log (q j) = log (p i) := by
    intro i
    rw [hp i, Nat.cast_prod, log_prod (fun j _ => by exact_mod_cast hq0 j)]
  -- the sum which gives the value of a node
  have hvalue : ∀ (f : ℕ → ℝ) (c : Fin (n + 1) → ℝ),
      (∀ r ∈ primes p, f r ≠ 0 → ∃ j, r ∣ q j) →
      (∀ j r, r ∈ (q j).primeFactors → f r = ((q j).factorization r : ℝ) * c j * log r) →
      ∑ r ∈ primes p, f r = ∑ j, c j * log (q j) := by
    intro f c h1 h2
    rw [hsplitsum f h1]
    refine sum_congr rfl fun j _ => ?_
    rw [← hlogq j, mul_sum]
    exact sum_congr rfl fun r hr => by rw [h2 j r hr]; ring
  have hexq : ∀ r ∈ primes p, ∀ i : Fin (n + 1), (p i).factorization r ≠ 0 → ∃ j, r ∣ q j := by
    intro r hr i h
    have hrp := Nat.prime_of_mem_primeFactors hr
    have h1 : r ∣ p i := Nat.dvd_of_factorization_pos h
    rw [hp i] at h1
    obtain ⟨j, -, hj⟩ := (Nat.prime_iff.1 hrp).exists_mem_finset_dvd h1
    exact ⟨j, hj⟩
  have hexpo_q : ∀ (U : TwoPrimesNoCommonPrime.Tree (n + 1)) (r : ℕ), r ∈ primes p → U.expo p r ≠ 0 → ∃ j, r ∣ q j := by
    intro U r hr h
    obtain ⟨i, hi⟩ := leaves_nonempty U
    have hle : ∀ V : TwoPrimesNoCommonPrime.Tree (n + 1), ∀ i ∈ V.leaves, V.expo p r ≤ (TwoPrimesNoCommonPrime.Tree.leaf i).expo p r := by
      intro V
      induction V with
      | leaf k =>
        intro i hi
        rw [TwoPrimesNoCommonPrime.Tree.leaves, mem_singleton] at hi
        rw [hi]
      | node C D ihC ihD =>
        intro i hi
        rw [TwoPrimesNoCommonPrime.Tree.leaves, mem_union] at hi
        rcases hi with h | h
        · exact le_trans (min_le_left _ _) (ihC i h)
        · exact le_trans (min_le_right _ _) (ihD i h)
    refine hexq r hr i fun h0 => h (le_antisymm ?_ (expo_nonneg p r U))
    refine le_trans (hle U i hi) ?_
    simp only [TwoPrimesNoCommonPrime.Tree.expo, h0, Nat.cast_zero, zero_div, le_refl]
  -- the numbers of the chain
  have hleaf : ∀ (i j : Fin (n + 1)) (r : ℕ), r ∈ (q j).primeFactors →
      (TwoPrimesNoCommonPrime.Tree.leaf i).expo p r = if j = i then 0 else ((q j).factorization r : ℝ) / log (p i) := by
    intro i j r hr
    rw [Nat.mem_primeFactors] at hr
    simp only [TwoPrimesNoCommonPrime.Tree.expo, hfac r hr.1 i j hr.2.1]
    split_ifs
    · simp
    · rfl
  have hchain : ∀ (m : ℕ) (hm : m < n + 1) (j : Fin (n + 1)) (r : ℕ), r ∈ (q j).primeFactors →
      (chain n m hm).expo p r
        = if (j : ℕ) ≤ m then 0 else ((q j).factorization r : ℝ) / log (p 0) := by
    intro m
    induction m with
    | zero =>
      intro hm j r hr
      rw [chain, hleaf _ j r hr]
      have e : (⟨0, hm⟩ : Fin (n + 1)) = 0 := rfl
      rw [e]
      by_cases h : j = 0
      · rw [ite_eq_left h, if_pos (by rw [h]; exact le_rfl)]
      · have h' : ¬ (j : ℕ) ≤ 0 := fun hc => h (Fin.ext (by simpa using hc))
        rw [if_neg h, if_neg h']
    | succ m ih =>
      intro hm j r hr
      change min ((chain n m (by omega)).expo p r) ((TwoPrimesNoCommonPrime.Tree.leaf ⟨m + 1, hm⟩).expo p r) = _
      rw [ih (by omega) j r hr, hleaf _ j r hr]
      have hnn : 0 ≤ ((q j).factorization r : ℝ) := Nat.cast_nonneg _
      by_cases h1 : (j : ℕ) ≤ m
      · rw [if_pos h1, if_pos (by omega : (j : ℕ) ≤ m + 1)]
        refine min_eq_left ?_
        split_ifs
        · exact le_rfl
        · exact div_nonneg hnn (hlogp _).le
      by_cases h2 : j = ⟨m + 1, hm⟩
      · have h3 : (j : ℕ) ≤ m + 1 := by rw [h2]
        rw [if_neg h1, if_pos h2, if_pos h3]
        exact min_eq_right (div_nonneg hnn (hlogp 0).le)
      · have h3 : ¬ (j : ℕ) ≤ m + 1 := by
          intro hc
          exact h2 (Fin.ext (show (j : ℕ) = m + 1 by omega))
        rw [if_neg h1, if_neg h2, if_neg h3]
        refine min_eq_left ?_
        refine div_le_div_of_nonneg_left hnn (hlogp _) ?_
        exact log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (hp0 _)) (by exact_mod_cast hp0max _)
  -- the value of the node which adds the base `m + 1`
  have hrho : ∀ (m : ℕ) (hm : m + 1 < n + 1),
      rho p (chain n m (by omega)) (.leaf ⟨m + 1, hm⟩)
        = 1 + log (q ⟨m + 1, hm⟩) / log (p 0) := by
    intro m hm
    set k : Fin (n + 1) := ⟨m + 1, hm⟩ with hk
    set c : Fin (n + 1) → ℝ := fun j => if j = k then (log (p 0))⁻¹ else (log (p k))⁻¹ with hc
    have h := hvalue (fun r => max ((chain n m (by omega)).expo p r) ((TwoPrimesNoCommonPrime.Tree.leaf k).expo p r) * log r) c
      (fun r hr h0 => by
        by_cases h1 : (chain n m (by omega)).expo p r = 0
        · by_cases h2 : (TwoPrimesNoCommonPrime.Tree.leaf k).expo p r = 0
          · exact absurd (by rw [h1, h2, max_self, zero_mul]) h0
          · exact hexpo_q _ r hr h2
        · exact hexpo_q _ r hr h1)
      (fun j r hr => by
        have hnn : 0 ≤ ((q j).factorization r : ℝ) := Nat.cast_nonneg _
        rw [hchain m (by omega) j r hr, hleaf k j r hr]
        congr 1
        by_cases h1 : j = k
        · have h2 : ¬ (j : ℕ) ≤ m := by rw [h1, hk]; simp
          rw [if_neg h2, if_pos h1, hc]
          dsimp only
          rw [if_pos h1, max_eq_left (div_nonneg hnn (hlogp 0).le), div_eq_mul_inv]
        · rw [if_neg h1, hc]
          dsimp only
          rw [if_neg h1, ← div_eq_mul_inv]
          refine max_eq_right ?_
          split_ifs
          · exact div_nonneg hnn (hlogp _).le
          · refine div_le_div_of_nonneg_left hnn (hlogp _) ?_
            exact log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (hp0 _))
              (by exact_mod_cast hp0max _))
    rw [rho, h, ← add_sum_erase univ (fun j => c j * log (q j)) (mem_univ k)]
    have e1 : c k = (log (p 0))⁻¹ := by rw [hc]; dsimp only; rw [if_pos rfl]
    have e2 : ∑ j ∈ univ.erase k, c j * log (q j) = (log (p k))⁻¹ * log (p k) := by
      conv_rhs => arg 2; rw [← hsumq k]
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [hc]; dsimp only; rw [if_neg (mem_erase.1 hj).1]
    rw [e1, e2, inv_mul_cancel₀ (hlogp k).ne', inv_mul_eq_div, add_comm]
  have hcost : ∀ (m : ℕ) (hm : m < n + 1),
      (chain n m hm).CostLe p (1 + log (q (Fin.last n)) / log (p 0)) := by
    intro m
    induction m with
    | zero => intro _; exact trivial
    | succ m ih =>
      intro hm
      refine ⟨ih (by omega), trivial, ?_⟩
      rw [hrho m hm]
      have h1 : q ⟨m + 1, hm⟩ ≤ q (Fin.last n) := hmono.monotone (Fin.le_last _)
      have h2 : log (q ⟨m + 1, hm⟩) ≤ log (q (Fin.last n)) :=
        log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (hq0 _)) (by exact_mod_cast h1)
      have h3 := div_le_div_of_nonneg_right h2 (hlogp 0).le
      linarith
  have hleaves : ∀ (m : ℕ) (hm : m < n + 1) (i : Fin (n + 1)), (i : ℕ) ≤ m → i ∈ (chain n m hm).leaves := by
    intro m
    induction m with
    | zero =>
      intro hm i hi
      rw [chain, TwoPrimesNoCommonPrime.Tree.leaves, mem_singleton]
      exact Fin.ext (show (i : ℕ) = 0 by omega)
    | succ m ih =>
      intro hm i hi
      rw [chain, TwoPrimesNoCommonPrime.Tree.leaves, mem_union]
      rcases Nat.lt_or_ge m i with h | h
      · right
        rw [TwoPrimesNoCommonPrime.Tree.leaves, mem_singleton]
        exact Fin.ext (show (i : ℕ) = m + 1 by omega)
      · exact Or.inl (ih (by omega) i h)
  refine ⟨hp2, hnodiv, chain n n (by omega), ?_, hcost n (by omega), ?_⟩
  · by_contra h
    obtain ⟨r, hr, hdvd⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨i, hi⟩ := hnodiv r hr
    exact hi (hdvd.trans (gcdOf_dvd (chain n n (by omega)) i (hleaves n _ i (by omega))))
  · set k : Fin (n + 1) := Fin.last n with hk
    have h0k : (0 : Fin (n + 1)) ≠ k := by
      intro h
      have := congrArg Fin.val h
      simp [hk] at this
      omega
    set A : Finset (Fin (n + 1)) := univ.erase k with hAd
    have hA : A.Nonempty := ⟨0, mem_erase.2 ⟨h0k, mem_univ _⟩⟩
    have hB : ({k} : Finset (Fin (n + 1))).Nonempty := singleton_nonempty k
    obtain ⟨rA, hrA, hdA⟩ := Nat.exists_prime_and_dvd (show q k ≠ 1 by have := hq k; omega)
    obtain ⟨rB, hrB, hdB⟩ := Nat.exists_prime_and_dvd (show p k ≠ 1 by have := hp2 k; omega)
    refine ⟨A, {k}, hA, hB, ?_, ⟨rA, hrA, fun i hi => ?_⟩, ⟨rB, hrB, fun i hi => ?_⟩, ?_⟩
    · rw [hAd, union_comm, ← insert_eq, insert_erase (mem_univ k)]
    · exact hdA.trans (hdvdp i k (mem_erase.1 hi).1.symm)
    · rw [mem_singleton] at hi
      rw [hi]; exact hdB
    · have hB1 : lam p {k} hB = 1 := by
        rw [lam, ← sum_leaf hp2 k]
        refine sum_congr rfl fun r _ => ?_
        rw [expoF, inf'_singleton]
        rfl
      have hAe : ∀ (j : Fin (n + 1)) (r : ℕ), r ∈ (q j).primeFactors →
          expoF p A hA r = ((q j).factorization r : ℝ) * (if j = k then (log (p 0))⁻¹ else 0) := by
        intro j r hr
        have hnn : 0 ≤ ((q j).factorization r : ℝ) := Nat.cast_nonneg _
        have hl : ∀ i, ((p i).factorization r : ℝ) / log (p i)
            = if j = i then 0 else ((q j).factorization r : ℝ) / log (p i) := fun i => hleaf i j r hr
        by_cases h : j = k
        · rw [if_pos h, ← div_eq_mul_inv]
          refine le_antisymm ?_ (le_inf' _ _ fun i hi => ?_)
          · refine le_trans (inf'_le (fun i => ((p i).factorization r : ℝ) / log (p i))
              (mem_erase.2 ⟨h0k, mem_univ _⟩)) ?_
            rw [hl 0, if_neg (by rw [h]; exact h0k.symm)]
          · rw [hl i, if_neg (by rw [h]; exact (mem_erase.1 hi).1.symm)]
            refine div_le_div_of_nonneg_left hnn (hlogp _) ?_
            exact log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (hp0 _))
              (by exact_mod_cast hp0max _)
        · rw [if_neg h, mul_zero]
          refine le_antisymm ?_ (expoF_nonneg A hA r)
          refine le_trans (inf'_le (fun i => ((p i).factorization r : ℝ) / log (p i))
            (mem_erase.2 ⟨h, mem_univ j⟩)) ?_
          rw [hl j, if_pos rfl]
      have hA1 : lam p A hA = log (q k) / log (p 0) := by
        have h := hvalue (fun r => expoF p A hA r * log r)
          (fun j => if j = k then (log (p 0))⁻¹ else 0)
          (fun r hr h0 => by
            have h1 : expoF p A hA r ≠ 0 := fun h => h0 (by rw [h, zero_mul])
            refine hexq r hr 0 fun hz => h1 (le_antisymm ?_ (expoF_nonneg A hA r))
            refine le_trans (inf'_le (fun i => ((p i).factorization r : ℝ) / log (p i))
              (mem_erase.2 ⟨h0k, mem_univ _⟩)) ?_
            rw [hz, Nat.cast_zero, zero_div])
          (fun j r hr => by rw [hAe j r hr])
        rw [lam, h]
        rw [sum_eq_single_of_mem k (mem_univ k) (fun j _ hj => by rw [if_neg hj, zero_mul]),
          if_pos rfl, inv_mul_eq_div]
      rw [hA1, hB1, add_comm]

end TwoPrimesExactTree
