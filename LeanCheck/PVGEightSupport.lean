import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# The smallest support of a boundary law on the complete graph

A boundary law on a finite set `V` of sites is a probability law on sign patterns
`V → {1, -1}` with fair bits and all pair correlations `-1 / (|V| - 1)`.
`HasLaw V k` says that such a law exists with at most `k` patterns of positive probability.

Main results:
* `HasLaw.double`: from `V` to two copies of `V`, with the rows of a Hadamard matrix;
* `hasLaw_odd`: a law on two copies of `V` from a core matrix `C`;
* explicit upper bounds for 4, 6, 8, 10, 12, 14, 16, 20, 24, 28 sites;
* `IsBoundaryLaw.lower_four`, `IsBoundaryLaw.lower_two`: at least `n + 3` patterns if
  `4 ∣ n`, `n ≥ 8`, and at least `n + 4` if `n ≡ 2 (mod 4)`, `n ≥ 6`.
-/

open Finset

namespace PVGEight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `s` is the set of patterns of positive probability and `p` gives the probabilities. -/
structure IsBoundaryLaw (s : Finset (V → ℤ)) (p : (V → ℤ) → ℝ) : Prop where
  pos : ∀ x ∈ s, 0 < p x
  sign : ∀ x ∈ s, ∀ v, x v = 1 ∨ x v = -1
  total : ∑ x ∈ s, p x = 1
  fair : ∀ v, ∑ x ∈ s, p x * (x v : ℝ) = 0
  corr : ∀ u v, u ≠ v →
    ∑ x ∈ s, p x * ((x u : ℝ) * (x v : ℝ)) = -1 / ((Fintype.card V : ℝ) - 1)

/-- A boundary law on `V` with at most `k` patterns exists. -/
def HasLaw (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) : Prop :=
  ∃ (s : Finset (V → ℤ)) (p : (V → ℤ) → ℝ), IsBoundaryLaw s p ∧ s.card ≤ k

/-- A weighted finite family of patterns, repetitions allowed, gives a law. -/
theorem hasLaw_of_family {ι : Type*} [Fintype ι] (w : ι → ℝ) (X : ι → V → ℤ)
    (hw : ∀ i, 0 < w i) (hs : ∀ i v, X i v = 1 ∨ X i v = -1) (ht : ∑ i, w i = 1)
    (hf : ∀ v, ∑ i, w i * (X i v : ℝ) = 0)
    (hc : ∀ u v, u ≠ v →
      ∑ i, w i * ((X i u : ℝ) * (X i v : ℝ)) = -1 / ((Fintype.card V : ℝ) - 1)) :
    HasLaw V (Fintype.card ι) := by
  classical
  have key : ∀ f : (V → ℤ) → ℝ,
      ∑ x ∈ univ.image X, (∑ i ∈ univ.filter (fun i => X i = x), w i) * f x
        = ∑ i, w i * f (X i) := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image X) (g := X)
      (fun i hi => mem_image_of_mem X hi)]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]
  refine ⟨univ.image X, fun x => ∑ i ∈ univ.filter (fun i => X i = x), w i, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      exact sum_pos (fun j _ => hw j) ⟨i, by simp⟩
    · intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      exact hs i
    · have := key (fun _ => 1)
      simpa [ht] using this
    · intro v
      rw [key (fun x => (x v : ℝ))]; exact hf v
    · intro u v huv
      rw [key (fun x => (x u : ℝ) * (x v : ℝ))]; exact hc u v huv
  · exact card_image_le.trans (le_of_eq (Finset.card_univ))

/-- What is used of a Hadamard matrix: signs `U k v`, with columns of sum `0` that are
pairwise orthogonal. For a Hadamard matrix with a constant column these are its rows
restricted to other columns, see `rows_of_hadamard`. -/
structure IsRows {K : Type*} [Fintype K] (U : K → V → ℤ) : Prop where
  sign : ∀ k v, U k v = 1 ∨ U k v = -1
  sum : ∀ v, ∑ k, U k v = 0
  orth : ∀ u v, u ≠ v → ∑ k, U k u * U k v = 0

omit [Fintype V] [DecidableEq V] in
theorem rows_of_hadamard {K : Type*} [Fintype K] {L : Type*} (H : K → L → ℤ) (c : L)
    (j : V → L) (hj : Function.Injective j) (hjc : ∀ v, j v ≠ c)
    (hs : ∀ k l, H k l = 1 ∨ H k l = -1) (hc : ∀ k, H k c = 1)
    (ho : ∀ a b, a ≠ b → ∑ k, H k a * H k b = 0) : IsRows (fun k v => H k (j v)) := by
  refine ⟨fun k v => hs k _, fun v => ?_, fun u v huv => ho _ _ (fun h => huv (hj h))⟩
  have := ho (j v) c (hjc v)
  simpa [hc] using this

/-- **Doubling**: `S(2m) ≤ S(m) + N`. -/
theorem HasLaw.double {a : ℕ} (h : HasLaw V a) (hV : 2 ≤ Fintype.card V)
    {K : Type*} [Fintype K] [Nonempty K] (U : K → V → ℤ) (hU : IsRows U) :
    HasLaw (V ⊕ V) (a + Fintype.card K) := by
  obtain ⟨s, p, hp, hcard⟩ := h
  have hm : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  have hN : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  set m : ℝ := (Fintype.card V : ℝ) with hmdef
  set N : ℝ := (Fintype.card K : ℝ) with hNdef
  have h1 : (0 : ℝ) < 2 * m - 1 := by linarith
  have h2 : (0 : ℝ) < m - 1 := by linarith
  have hUs : ∀ v, ∑ k, (U k v : ℝ) = 0 := fun v => by exact_mod_cast hU.sum v
  have hUo : ∀ u v, u ≠ v → ∑ k, (U k u : ℝ) * (U k v : ℝ) = 0 := fun u v huv => by
    exact_mod_cast hU.orth u v huv
  have hsq : ∀ k v, (U k v : ℝ) * (U k v : ℝ) = 1 := fun k v => by
    rcases hU.sign k v with h | h <;> simp [h]
  have psq : ∀ v, ∑ x ∈ s, p x * ((x v : ℝ) * (x v : ℝ)) = 1 := fun v => by
    rw [← hp.total]
    refine sum_congr rfl fun x hx => ?_
    rcases hp.sign x hx v with h | h <;> simp [h]
  -- sums over the family
  have key : ∀ f : (V ⊕ V → ℤ) → ℝ,
      ∑ i : K ⊕ s, (Sum.elim (fun _ => m / ((2 * m - 1) * N))
          (fun x : s => (m - 1) / (2 * m - 1) * p x) i)
        * f (Sum.elim (fun k => Sum.elim (U k) (fun v => -U k v))
          (fun x : s => Sum.elim (x : V → ℤ) (x : V → ℤ)) i)
      = m / ((2 * m - 1) * N) * ∑ k, f (Sum.elim (U k) (fun v => -U k v))
        + (m - 1) / (2 * m - 1) * ∑ x ∈ s, p x * f (Sum.elim x x) := by
    intro f
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← mul_sum, mul_sum s, ← Finset.sum_coe_sort s
      (fun x => (m - 1) / (2 * m - 1) * (p x * f (Sum.elim x x)))]
    congr 1
    exact sum_congr rfl fun x _ => by ring
  have hcV : ((Fintype.card (V ⊕ V) : ℕ) : ℝ) = 2 * m := by
    rw [Fintype.card_sum]; push_cast; ring
  have main := hasLaw_of_family (V := V ⊕ V) (ι := K ⊕ s)
    (Sum.elim (fun _ => m / ((2 * m - 1) * N)) (fun x : s => (m - 1) / (2 * m - 1) * p x))
    (Sum.elim (fun k => Sum.elim (U k) (fun v => -U k v))
      (fun x : s => Sum.elim (x : V → ℤ) (x : V → ℤ)))
    ?_ ?_ ?_ ?_ ?_
  · obtain ⟨t, q, hq, ht⟩ := main
    refine ⟨t, q, hq, ht.trans ?_⟩
    rw [Fintype.card_sum, Fintype.card_coe]; omega
  · rintro (k | x)
    · simp only [Sum.elim_inl]; positivity
    · simp only [Sum.elim_inr]; exact mul_pos (div_pos h2 h1) (hp.pos _ x.2)
  · rintro (k | x) (v | v)
    · simpa using hU.sign k v
    · rcases hU.sign k v with h | h <;> simp [h]
    · simpa using hp.sign _ x.2 v
    · simpa using hp.sign _ x.2 v
  · have := key (fun _ => 1)
    simp only [mul_one, sum_const, card_univ, nsmul_eq_mul, hp.total] at this
    have h1' : 2 * m - 1 ≠ 0 := h1.ne'
    have hN' : N ≠ 0 := hN.ne'
    have e : m / ((2 * m - 1) * N) * N = m / (2 * m - 1) := by field_simp
    rw [this, ← hNdef, e, ← add_div, div_eq_one_iff_eq h1']; ring
  · rintro (v | v)
    · rw [key (fun x => (x (Sum.inl v) : ℝ))]; simp [hUs, hp.fair]
    · rw [key (fun x => (x (Sum.inr v) : ℝ))]; simp [hUs, hp.fair]
  · have diag : m / ((2 * m - 1) * N) * (-N) + (m - 1) / (2 * m - 1) * 1
        = -1 / (2 * m - 1) := by field_simp; ring
    have off : (m - 1) / (2 * m - 1) * (-1 / (m - 1)) = -1 / (2 * m - 1) := by field_simp
    have e1 : ∀ v, ∑ k, (U k v : ℝ) * -(U k v : ℝ) = -N := fun v => by
      simp [hsq, hNdef]
    rintro (u | u) (v | v) huv <;> rw [hcV, key (fun x => (x _ : ℝ) * (x _ : ℝ))] <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Int.cast_neg]
    · have h : u ≠ v := fun h => huv (by rw [h])
      rw [hUo u v h, hp.corr u v h, ← hmdef, mul_zero, zero_add, off]
    · by_cases h : u = v
      · subst h; rw [e1, psq, diag]
      · have : ∑ k, (U k u : ℝ) * -(U k v : ℝ) = 0 := by simp [hUo u v h]
        rw [this, hp.corr u v h, ← hmdef, mul_zero, zero_add, off]
    · by_cases h : u = v
      · subst h
        have : ∑ k, -(U k u : ℝ) * (U k u : ℝ) = -N := by rw [← e1 u]; exact sum_congr rfl fun _ _ => by ring
        rw [this, psq, diag]
      · have : ∑ k, -(U k u : ℝ) * (U k v : ℝ) = 0 := by simp [hUo u v h]
        rw [this, hp.corr u v h, ← hmdef, mul_zero, zero_add, off]
    · have h : u ≠ v := fun h => huv (by rw [h])
      have : ∑ k, -(U k u : ℝ) * -(U k v : ℝ) = 0 := by simp [hUo u v h]
      rw [this, hp.corr u v h, ← hmdef, mul_zero, zero_add, off]

/-- The matrix of the second construction: zero diagonal, signs elsewhere, columns of
sum `0`, and inner products `-1` between different columns. -/
structure IsCore (C : V → V → ℤ) : Prop where
  diag : ∀ i, C i i = 0
  sign : ∀ j i, j ≠ i → C j i = 1 ∨ C j i = -1
  sum : ∀ i, ∑ j, C j i = 0
  inner : ∀ i l, i ≠ l → ∑ j, C j i * C j l = -1

/-- The pattern that splits the pair `j` with sign `e` and follows row `j` of `C` elsewhere. -/
def splitPattern (C : V → V → ℤ) (j : V) (e : Bool) : V ⊕ V → ℤ :=
  Sum.elim (fun i => if i = j then (if e then 1 else -1) else C j i)
    (fun i => if i = j then (if e then -1 else 1) else C j i)

/-- **The second construction**: `S(2m) ≤ N + 2m`. -/
theorem hasLaw_odd (hV : 2 ≤ Fintype.card V) (C : V → V → ℤ) (hC : IsCore C)
    {K : Type*} [Fintype K] [Nonempty K] (U : K → V → ℤ) (hU : IsRows U) :
    HasLaw (V ⊕ V) (Fintype.card K + 2 * Fintype.card V) := by
  have hm : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  have hN : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  set m : ℝ := (Fintype.card V : ℝ) with hmdef
  set N : ℝ := (Fintype.card K : ℝ) with hNdef
  have h1 : (0 : ℝ) < 2 * m - 1 := by linarith
  have h2 : (0 : ℝ) < m - 1 := by linarith
  have hUs : ∀ v, ∑ k, (U k v : ℝ) = 0 := fun v => by exact_mod_cast hU.sum v
  have hUo : ∀ u v, u ≠ v → ∑ k, (U k u : ℝ) * (U k v : ℝ) = 0 := fun u v huv => by
    exact_mod_cast hU.orth u v huv
  have hsq : ∀ k v, (U k v : ℝ) * (U k v : ℝ) = 1 := fun k v => by
    rcases hU.sign k v with h | h <;> simp [h]
  have hCs : ∀ v, ∑ j, (C j v : ℝ) = 0 := fun v => by exact_mod_cast hC.sum v
  have hCi : ∀ u v, u ≠ v → ∑ j, (C j u : ℝ) * (C j v : ℝ) = -1 := fun u v huv => by
    exact_mod_cast hC.inner u v huv
  have key : ∀ f : (V ⊕ V → ℤ) → ℝ,
      ∑ i : K ⊕ (V × Bool), (Sum.elim (fun _ => (m - 1) / ((2 * m - 1) * N))
          (fun _ => 1 / (2 * (2 * m - 1))) i)
        * f (Sum.elim (fun k => Sum.elim (U k) (fun v => -U k v))
          (fun q => splitPattern C q.1 q.2) i)
      = (m - 1) / ((2 * m - 1) * N) * ∑ k, f (Sum.elim (U k) (fun v => -U k v))
        + 1 / (2 * (2 * m - 1)) *
          ∑ j, (f (splitPattern C j true) + f (splitPattern C j false)) := by
    intro f
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← mul_sum, ← mul_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
  have hcV : ((Fintype.card (V ⊕ V) : ℕ) : ℝ) = 2 * m := by
    rw [Fintype.card_sum]; push_cast; ring
  have main := hasLaw_of_family (V := V ⊕ V) (ι := K ⊕ (V × Bool))
    (Sum.elim (fun _ => (m - 1) / ((2 * m - 1) * N)) (fun _ => 1 / (2 * (2 * m - 1))))
    (Sum.elim (fun k => Sum.elim (U k) (fun v => -U k v)) (fun q => splitPattern C q.1 q.2))
    ?_ ?_ ?_ ?_ ?_
  · obtain ⟨t, q, hq, ht⟩ := main
    refine ⟨t, q, hq, ht.trans ?_⟩
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]; omega
  · rintro (k | x)
    · simp only [Sum.elim_inl]; positivity
    · simp only [Sum.elim_inr]; positivity
  · rintro (k | ⟨j, e⟩) (v | v)
    · simpa using hU.sign k v
    · rcases hU.sign k v with h | h <;> simp [h]
    · by_cases h : v = j
      · cases e <;> simp [splitPattern, h]
      · simpa [splitPattern, h] using hC.sign j v (Ne.symm h)
    · by_cases h : v = j
      · cases e <;> simp [splitPattern, h]
      · simpa [splitPattern, h] using hC.sign j v (Ne.symm h)
  · have := key (fun _ => 1)
    simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at this
    have h1' : 2 * m - 1 ≠ 0 := h1.ne'
    have hN' : N ≠ 0 := hN.ne'
    have e : (m - 1) / ((2 * m - 1) * N) * N = (m - 1) / (2 * m - 1) := by field_simp
    have e' : 1 / (2 * (2 * m - 1)) * (m * (1 + 1)) = m / (2 * m - 1) := by field_simp; ring
    rw [this, ← hNdef, ← hmdef, e, e', ← add_div, div_eq_one_iff_eq h1']; ring
  · have e2 : ∀ v j, (if v = j then (0 : ℝ) else 2 * (C j v : ℝ)) = 2 * (C j v : ℝ) := by
      intro v j; split_ifs with h
      · subst h; simp [hC.diag]
      · rfl
    rintro (v | v)
    · rw [key (fun x => (x (Sum.inl v) : ℝ))]
      have : ∀ j, ((splitPattern C j true (Sum.inl v) : ℤ) : ℝ)
          + ((splitPattern C j false (Sum.inl v) : ℤ) : ℝ) = 2 * (C j v : ℝ) := by
        intro j; rw [← e2]; by_cases h : v = j <;> simp [splitPattern, h]; ring
      simp only [this, ← mul_sum, hCs, Sum.elim_inl, hUs]; ring
    · rw [key (fun x => (x (Sum.inr v) : ℝ))]
      have : ∀ j, ((splitPattern C j true (Sum.inr v) : ℤ) : ℝ)
          + ((splitPattern C j false (Sum.inr v) : ℤ) : ℝ) = 2 * (C j v : ℝ) := by
        intro j; rw [← e2]; by_cases h : v = j <;> simp [splitPattern, h]; ring
      simp only [this, ← mul_sum, hCs, Sum.elim_inr, Int.cast_neg, sum_neg_distrib, hUs]; ring
  · -- values of the two copies of `i` in a split pattern
    have val : ∀ j i, (∀ e, splitPattern C j e (Sum.inl i) = if i = j then (if e then 1 else -1) else C j i)
        ∧ (∀ e, splitPattern C j e (Sum.inr i) = if i = j then (if e then -1 else 1) else C j i) :=
      fun j i => ⟨fun e => rfl, fun e => rfl⟩
    have off : (m - 1) / ((2 * m - 1) * N) * 0 + 1 / (2 * (2 * m - 1)) * (2 * (-1))
        = -1 / (2 * m - 1) := by field_simp; ring
    -- different pairs, any copies
    have cross : ∀ (a b : V → V ⊕ V), (a = Sum.inl ∨ a = Sum.inr) → (b = Sum.inl ∨ b = Sum.inr) →
        ∀ u v, u ≠ v → ∑ j, (((splitPattern C j true (a u) : ℤ) : ℝ) * (splitPattern C j true (b v) : ℤ)
          + ((splitPattern C j false (a u) : ℤ) : ℝ) * (splitPattern C j false (b v) : ℤ)) = 2 * (-1) := by
      intro a b ha hb u v huv
      rw [← hCi u v huv, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases hu : u = j
      · have hv : v ≠ j := fun h => huv (hu.trans h.symm)
        have h0 : (C j u : ℝ) = 0 := by rw [hu, hC.diag]; simp
        rw [h0]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          simp [splitPattern, hu, hv]
      · by_cases hv : v = j
        · have h0 : (C j v : ℝ) = 0 := by rw [hv, hC.diag]; simp
          rw [h0]
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
            simp [splitPattern, hu, hv]
        · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
            simp [splitPattern, hu, hv] <;> ring
    -- the two copies of one site
    have same : ∀ u, ∑ j, (((splitPattern C j true (Sum.inl u) : ℤ) : ℝ) * (splitPattern C j true (Sum.inr u) : ℤ)
          + ((splitPattern C j false (Sum.inl u) : ℤ) : ℝ) * (splitPattern C j false (Sum.inr u) : ℤ))
        = 2 * m - 4 := by
      intro u
      have : ∀ j, (((splitPattern C j true (Sum.inl u) : ℤ) : ℝ) * (splitPattern C j true (Sum.inr u) : ℤ)
          + ((splitPattern C j false (Sum.inl u) : ℤ) : ℝ) * (splitPattern C j false (Sum.inr u) : ℤ))
          = 2 - (if u = j then 4 else 0) := by
        intro j
        by_cases h : u = j
        · simp [splitPattern, h]; norm_num
        · rcases hC.sign j u (Ne.symm h) with h' | h' <;> simp [splitPattern, h, h'] <;> norm_num
      simp only [this, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq,
        mem_univ, ite_true, ← hmdef]
      ring
    have diag : (m - 1) / ((2 * m - 1) * N) * (-N) + 1 / (2 * (2 * m - 1)) * (2 * m - 4)
        = -1 / (2 * m - 1) := by field_simp; ring
    have e1 : ∀ v, ∑ k, (U k v : ℝ) * -(U k v : ℝ) = -N := fun v => by
      simp [hsq, hNdef]
    rintro (u | u) (v | v) huv <;> rw [hcV, key (fun x => (x _ : ℝ) * (x _ : ℝ))] <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Int.cast_neg]
    · have h : u ≠ v := fun h => huv (by rw [h])
      rw [hUo u v h, cross Sum.inl Sum.inl (.inl rfl) (.inl rfl) u v h, off]
    · by_cases h : u = v
      · subst h; rw [e1, same, diag]
      · have : ∑ k, (U k u : ℝ) * -(U k v : ℝ) = 0 := by simp [hUo u v h]
        rw [this, cross Sum.inl Sum.inr (.inl rfl) (.inr rfl) u v h, off]
    · by_cases h : u = v
      · subst h
        have : ∑ k, -(U k u : ℝ) * (U k u : ℝ) = -N := by rw [← e1 u]; exact sum_congr rfl fun _ _ => by ring
        rw [this, ← diag, ← same u]
        congr 2
        exact sum_congr rfl fun _ _ => by ring
      · have : ∑ k, -(U k u : ℝ) * (U k v : ℝ) = 0 := by simp [hUo u v h]
        rw [this, cross Sum.inr Sum.inl (.inr rfl) (.inl rfl) u v h, off]
    · have h : u ≠ v := fun h => huv (by rw [h])
      have : ∑ k, -(U k u : ℝ) * -(U k v : ℝ) = 0 := by simp [hUo u v h]
      rw [this, cross Sum.inr Sum.inr (.inr rfl) (.inr rfl) u v h, off]

/-! ### Lower bounds -/

section lower
variable {s : Finset (V → ℤ)} {p : (V → ℤ) → ℝ}

/-- The second moment of `a · X` for a boundary law. -/
theorem IsBoundaryLaw.second_moment (h : IsBoundaryLaw s p) (a : V → ℝ) :
    ∑ x ∈ s, p x * (∑ v, a v * (x v : ℝ)) ^ 2
      = ∑ v, a v ^ 2 + -1 / ((Fintype.card V : ℝ) - 1) * ((∑ v, a v) ^ 2 - ∑ v, a v ^ 2) := by
  set c : ℝ := -1 / ((Fintype.card V : ℝ) - 1) with hc
  have sq : ∀ v, ∑ x ∈ s, p x * ((x v : ℝ) * (x v : ℝ)) = 1 := fun v => by
    rw [← h.total]
    refine sum_congr rfl fun x hx => ?_
    rcases h.sign x hx v with h | h <;> simp [h]
  have e : ∀ u v, ∑ x ∈ s, p x * ((x u : ℝ) * (x v : ℝ))
      = c + (if u = v then 1 - c else 0) := by
    intro u v; split_ifs with huv
    · subst huv; rw [sq]; ring
    · rw [h.corr u v huv]; ring
  calc ∑ x ∈ s, p x * (∑ v, a v * (x v : ℝ)) ^ 2
      = ∑ x ∈ s, ∑ u, ∑ v, a u * a v * (p x * ((x u : ℝ) * (x v : ℝ))) := by
        refine sum_congr rfl fun x _ => ?_
        rw [pow_two, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun v _ => by ring
    _ = ∑ u, ∑ v, a u * a v * ∑ x ∈ s, p x * ((x u : ℝ) * (x v : ℝ)) := by
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun v _ => by rw [mul_sum]
    _ = ∑ u, (a u * c * (∑ v, a v) + a u ^ 2 * (1 - c)) := by
        refine sum_congr rfl fun u _ => ?_
        simp only [e, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
        rw [mul_sum]
        congr 1
        · exact sum_congr rfl fun v _ => by ring
        · ring
    _ = _ := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul]; ring

/-- Every pattern of positive probability is balanced. -/
theorem IsBoundaryLaw.balanced (h : IsBoundaryLaw s p) (hV : 2 ≤ Fintype.card V)
    {x : V → ℤ} (hx : x ∈ s) : ∑ v, x v = 0 := by
  have hm : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  have h2 := h.second_moment (fun _ => 1)
  have h0 : (Fintype.card V : ℝ) + -1 / ((Fintype.card V : ℝ) - 1)
      * ((Fintype.card V : ℝ) ^ 2 - Fintype.card V) = 0 := by
    have : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, h0] at h2
  have := (sum_eq_zero_iff_of_nonneg
    (fun y hy => mul_nonneg (h.pos y hy).le (sq_nonneg _))).mp h2 x hx
  have h3 : (∑ v, (x v : ℝ)) = 0 := by
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (IsBoundaryLaw.pos ‹_› x hx).ne'
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp h
  exact_mod_cast h3

omit [DecidableEq V] in
/-- For balanced sign patterns, `x · y + n` is a multiple of `4`. -/
theorem four_dvd {x y : V → ℤ} (hx : ∀ v, x v = 1 ∨ x v = -1) (hy : ∀ v, y v = 1 ∨ y v = -1)
    (bx : ∑ v, x v = 0) (by' : ∑ v, y v = 0) :
    (4 : ℤ) ∣ ∑ v, x v * y v + Fintype.card V := by
  have : ∑ v, x v * y v + Fintype.card V = ∑ v, (x v - 1) * (y v - 1) := by
    have : ∀ v, (x v - 1) * (y v - 1) = x v * y v - x v - y v + 1 := fun v => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, bx, by', sum_const, card_univ]
    simp
  rw [this]
  refine dvd_sum fun v _ => ?_
  rcases hx v with h | h <;> rcases hy v with h' | h' <;> simp [h, h']

/-- The two moments of `x · X` for a used pattern `x`. -/
theorem IsBoundaryLaw.moments (h : IsBoundaryLaw s p) (hV : 2 ≤ Fintype.card V)
    {x : V → ℤ} (hx : x ∈ s) :
    ∑ y ∈ s, p y * ((∑ v, x v * y v : ℤ) : ℝ) ^ 2
        = (Fintype.card V : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1)
      ∧ ∑ y ∈ s, p y * ((∑ v, x v * y v : ℤ) : ℝ) = 0 := by
  have hm : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  constructor
  · have h2 := h.second_moment (fun v => (x v : ℝ))
    have b : ∑ v, (x v : ℝ) = 0 := by exact_mod_cast h.balanced hV hx
    have q : ∑ v, (x v : ℝ) ^ 2 = Fintype.card V := by
      have : ∀ v, (x v : ℝ) ^ 2 = 1 := fun v => by
        rcases h.sign x hx v with h | h <;> simp [h]
      simp [this]
    push_cast
    rw [h2, b, q]
    have : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  · push_cast
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun v _ => ?_
    have := h.fair v
    calc ∑ y ∈ s, p y * ((x v : ℝ) * (y v : ℝ)) = (x v : ℝ) * ∑ y ∈ s, p y * (y v : ℝ) := by
          rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
      _ = 0 := by rw [this, mul_zero]

omit [DecidableEq V] in
theorem self_product {x : V → ℤ} (hx : ∀ v, x v = 1 ∨ x v = -1) :
    ∑ v, x v * x v = Fintype.card V := by
  have : ∀ v, x v * x v = 1 := fun v => by rcases hx v with h | h <;> simp [h]
  simp [this]

/-- If `4 ∣ n` and `n ≥ 8`, a boundary law on `n` sites uses at least `n + 3` patterns. -/
theorem IsBoundaryLaw.lower_four (h : IsBoundaryLaw s p) (h4 : 4 ∣ Fintype.card V)
    (h8 : 8 ≤ Fintype.card V) : Fintype.card V + 3 ≤ s.card := by
  have hV : 2 ≤ Fintype.card V := by omega
  have hm : (8 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h8
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have atom : ∀ x ∈ s, p x * (n * (n + 4)) ≤ n ^ 2 / (n - 1) := by
    intro x hx
    obtain ⟨m2, m1⟩ := h.moments hV hx
    have tot : ∑ y ∈ s, p y * (((∑ v, x v * y v : ℤ) : ℝ) * (((∑ v, x v * y v : ℤ) : ℝ) + 4))
        = n ^ 2 / (n - 1) := by
      rw [← m2, ← add_zero (∑ y ∈ s, p y * ((∑ v, x v * y v : ℤ) : ℝ) ^ 2),
        ← mul_zero (4 : ℝ), ← m1, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [← tot]
    have nn : ∀ y ∈ s, 0 ≤ p y * (((∑ v, x v * y v : ℤ) : ℝ) * (((∑ v, x v * y v : ℤ) : ℝ) + 4)) := by
      intro y hy
      refine mul_nonneg (h.pos y hy).le ?_
      have hd := four_dvd (h.sign x hx) (h.sign y hy) (h.balanced hV hx) (h.balanced hV hy)
      obtain ⟨k, hk⟩ : (4 : ℤ) ∣ ∑ v, x v * y v := by omega
      rw [hk]
      have : 0 ≤ (4 * k) * (4 * k + 4) := by
        rcases le_or_gt 0 k with h | h
        · positivity
        · have h1 : k + 1 ≤ 0 := h
          nlinarith [mul_nonneg_of_nonpos_of_nonpos h.le h1]
      exact_mod_cast this
    have := single_le_sum nn hx
    rw [self_product (h.sign x hx)] at this
    simpa [← hn] using this
  have hs := sum_le_sum atom
  rw [← sum_mul, h.total, one_mul, sum_const, nsmul_eq_mul] at hs
  by_contra hlt
  have hc : (s.card : ℝ) ≤ n + 2 := by
    have : s.card ≤ Fintype.card V + 2 := by omega
    rw [hn]; exact_mod_cast this
  have h1 : 0 < n - 1 := by linarith
  have : n * (n + 4) ≤ (n + 2) * (n ^ 2 / (n - 1)) :=
    hs.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [← mul_div_assoc, le_div_iff₀ h1] at this
  nlinarith [mul_pos (by linarith : (0:ℝ) < n) (by linarith : (0:ℝ) < n - 4)]

/-- If `n ≡ 2 (mod 4)` and `n ≥ 6`, a boundary law on `n` sites uses at least `n + 4`
patterns. -/
theorem IsBoundaryLaw.lower_two (h : IsBoundaryLaw s p) (h4 : Fintype.card V % 4 = 2)
    (h6 : 6 ≤ Fintype.card V) : Fintype.card V + 4 ≤ s.card := by
  have hV : 2 ≤ Fintype.card V := by omega
  have hm : (6 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h6
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have atom : ∀ x ∈ s, p x * (n ^ 2 - 4) ≤ n ^ 2 / (n - 1) - 4 := by
    intro x hx
    obtain ⟨m2, -⟩ := h.moments hV hx
    have tot : ∑ y ∈ s, p y * (((∑ v, x v * y v : ℤ) : ℝ) ^ 2 - 4) = n ^ 2 / (n - 1) - 4 := by
      rw [← m2]
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, h.total, one_mul]
    rw [← tot]
    have nn : ∀ y ∈ s, 0 ≤ p y * (((∑ v, x v * y v : ℤ) : ℝ) ^ 2 - 4) := by
      intro y hy
      refine mul_nonneg (h.pos y hy).le ?_
      have hd := four_dvd (h.sign x hx) (h.sign y hy) (h.balanced hV hx) (h.balanced hV hy)
      obtain ⟨k, hk⟩ : ∃ k : ℤ, ∑ v, x v * y v = 4 * k + 2 :=
        ⟨(∑ v, x v * y v) / 4, by omega⟩
      rw [hk]
      have : 0 ≤ (4 * k + 2) ^ 2 - 4 := by
        rcases le_or_gt 0 k with h | h
        · nlinarith
        · have h1 : k + 1 ≤ 0 := h
          nlinarith [mul_nonneg_of_nonpos_of_nonpos h.le h1]
      exact_mod_cast this
    have := single_le_sum nn hx
    rw [self_product (h.sign x hx)] at this
    simpa [← hn] using this
  have hs := sum_le_sum atom
  rw [← sum_mul, h.total, one_mul, sum_const, nsmul_eq_mul] at hs
  by_contra hlt
  have hc : (s.card : ℝ) ≤ n + 3 := by
    have : s.card ≤ Fintype.card V + 3 := by omega
    rw [hn]; exact_mod_cast this
  have h1 : 0 < n - 1 := by linarith
  have e : n ^ 2 / (n - 1) - 4 = (n - 2) ^ 2 / (n - 1) := by field_simp; ring
  rw [e] at hs
  have : n ^ 2 - 4 ≤ (n + 3) * ((n - 2) ^ 2 / (n - 1)) :=
    hs.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [← mul_div_assoc, le_div_iff₀ h1] at this
  nlinarith

end lower

/-! ### Explicit values -/

/-- Only the number of sites matters. -/
theorem HasLaw.fin {k n : ℕ} (h : HasLaw V k) (hn : Fintype.card V = n) :
    HasLaw (Fin n) k := by
  obtain ⟨s, p, hp, hk⟩ := h
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hn
  have key : ∀ f : (V → ℤ) → ℝ, ∑ x : s, p x * f x = ∑ x ∈ s, p x * f x :=
    fun f => Finset.sum_coe_sort s (fun x => p x * f x)
  obtain ⟨t, q, hq, ht⟩ := hasLaw_of_family (V := Fin n) (ι := s) (fun x => p x)
    (fun x v => (x : V → ℤ) (e.symm v)) (fun x => hp.pos _ x.2) (fun x v => hp.sign _ x.2 _)
    (by rw [Finset.sum_coe_sort s p]; exact hp.total)
    (fun v => by rw [key (fun x => (x (e.symm v) : ℝ))]; exact hp.fair _)
    (fun u v huv => by
      rw [key (fun x => (x (e.symm u) : ℝ) * (x (e.symm v) : ℝ)),
        hp.corr _ _ (fun h => huv (e.symm.injective h)), hn, Fintype.card_fin])
  exact ⟨t, q, hq, ht.trans (by rw [Fintype.card_coe]; exact hk)⟩

/-- Sylvester's Hadamard matrix: the sign of the number of common binary digits
(up to four) of `k` and `v + 1`. -/
def syl (N n : ℕ) (k : Fin N) (v : Fin n) : ℤ :=
  let t := k.val &&& (v.val + 1)
  if (t % 2 + t / 2 % 2 + t / 4 % 2 + t / 8 % 2) % 2 = 0 then 1 else -1

/-- Paley's Hadamard matrix of order `q + 1`, `Q` being the list of nonzero squares mod `q`. -/
def paley (q : ℕ) (Q : List ℕ) (n : ℕ) (k : Fin (q + 1)) (v : Fin n) : ℤ :=
  if k.val = q then 1 else if (v.val + q - k.val) % q ∈ Q then 1 else -1

/-- The core of the squares mod `q`. -/
def qcore (q : ℕ) (Q : List ℕ) (j i : Fin q) : ℤ :=
  if j = i then 0 else if (j.val + q - i.val) % q ∈ Q then 1 else -1

/-- The core from the field with `9` elements `a + b i`; its nonzero squares are `±1, ±i`. -/
def core9 (x y : Fin 3 × Fin 3) : ℤ :=
  if x = y then 0 else if x.1 = y.1 ∨ x.2 = y.2 then 1 else -1

theorem syl4_3 : IsRows (syl 4 3) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem syl8_4 : IsRows (syl 8 4) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem syl8_5 : IsRows (syl 8 5) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem syl8_6 : IsRows (syl 8 6) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem syl8_7 : IsRows (syl 8 7) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem syl16_12 : IsRows (syl 16 12) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem syl16_13 : IsRows (syl 16 13) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem syl16_14 : IsRows (syl 16 14) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem paley12_8 : IsRows (paley 11 [1, 3, 4, 5, 9] 8) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem paley12_10 : IsRows (paley 11 [1, 3, 4, 5, 9] 10) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem paley12_11 : IsRows (paley 11 [1, 3, 4, 5, 9] 11) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem paley12_9 : IsRows (fun k (v : Fin 3 × Fin 3) =>
    paley 11 [1, 3, 4, 5, 9] 9 k ⟨3 * v.1.val + v.2.val, by omega⟩) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem core3 : IsCore (qcore 3 [1]) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem core5 : IsCore (qcore 5 [1, 4]) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem core7 : IsCore (qcore 7 [1, 2, 4]) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem core9' : IsCore core9 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem core11 : IsCore (qcore 11 [1, 3, 4, 5, 9]) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem core13 : IsCore (qcore 13 [1, 3, 4, 9, 10, 12]) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The six balanced patterns on four sites. -/
def six (i : Fin 6) (v : Fin 4) : ℤ :=
  if v.val ∈ ([[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]] : List (List ℕ))[i.val]! then 1 else -1

theorem hasLaw_4 : HasLaw (Fin 4) 6 := by
  have hs : ∀ i v, six i v = 1 ∨ six i v = -1 := by decide +kernel
  have hf : ∀ v, ∑ i, six i v = 0 := by decide +kernel
  have hc : ∀ u v, u ≠ v → ∑ i, six i u * six i v = -2 := by decide +kernel
  have := hasLaw_of_family (V := Fin 4) (ι := Fin 6) (fun _ => 1 / 6) six
    (fun _ => by norm_num) hs (by simp) (fun v => ?_) (fun u v huv => ?_)
  · simpa using this
  · rw [← mul_sum]
    have : ∑ i, (six i v : ℝ) = 0 := by exact_mod_cast hf v
    rw [this, mul_zero]
  · rw [← mul_sum]
    have : ∑ i, (six i u : ℝ) * (six i v : ℝ) = -2 := by exact_mod_cast hc u v huv
    rw [this, Fintype.card_fin]; norm_num

theorem hasLaw_6 : HasLaw (Fin 6) 10 := (hasLaw_odd (by simp) _ core3 _ syl4_3).fin (by simp)
theorem hasLaw_8 : HasLaw (Fin 8) 14 := (hasLaw_4.double (by simp) _ syl8_4).fin (by simp)
theorem hasLaw_10 : HasLaw (Fin 10) 18 := (hasLaw_odd (by simp) _ core5 _ syl8_5).fin (by simp)
theorem hasLaw_12 : HasLaw (Fin 12) 18 := (hasLaw_6.double (by simp) _ syl8_6).fin (by simp)
theorem hasLaw_14 : HasLaw (Fin 14) 22 := (hasLaw_odd (by simp) _ core7 _ syl8_7).fin (by simp)
theorem hasLaw_16 : HasLaw (Fin 16) 26 := (hasLaw_8.double (by simp) _ paley12_8).fin (by simp)
theorem hasLaw_18 : HasLaw (Fin 18) 30 := (hasLaw_odd (by simp) _ core9' _ paley12_9).fin (by simp)
theorem hasLaw_20 : HasLaw (Fin 20) 30 := (hasLaw_10.double (by simp) _ paley12_10).fin (by simp)
theorem hasLaw_22 : HasLaw (Fin 22) 34 := (hasLaw_odd (by simp) _ core11 _ paley12_11).fin (by simp)
theorem hasLaw_24 : HasLaw (Fin 24) 34 := (hasLaw_12.double (by simp) _ syl16_12).fin (by simp)
theorem hasLaw_26 : HasLaw (Fin 26) 42 := (hasLaw_odd (by simp) _ core13 _ syl16_13).fin (by simp)
theorem hasLaw_28 : HasLaw (Fin 28) 38 := (hasLaw_14.double (by simp) _ syl16_14).fin (by simp)

/-- The smallest number of patterns of a boundary law on `n` sites. -/
noncomputable def S (n : ℕ) : ℕ := sInf {k | HasLaw (Fin n) k}

theorem S_le {n k : ℕ} (h : HasLaw (Fin n) k) : S n ≤ k := Nat.sInf_le h

theorem S_lower_four {n k : ℕ} (h : HasLaw (Fin n) k) (h4 : 4 ∣ n) (h8 : 8 ≤ n) :
    n + 3 ≤ S n := by
  obtain ⟨s, p, hp, hc⟩ : HasLaw (Fin n) (S n) := Nat.sInf_mem (s := {k | HasLaw (Fin n) k}) ⟨k, h⟩
  have := hp.lower_four (by simpa using h4) (by simpa using h8)
  rw [Fintype.card_fin] at this; omega

theorem S_lower_two {n k : ℕ} (h : HasLaw (Fin n) k) (h4 : n % 4 = 2) (h6 : 6 ≤ n) :
    n + 4 ≤ S n := by
  obtain ⟨s, p, hp, hc⟩ : HasLaw (Fin n) (S n) := Nat.sInf_mem (s := {k | HasLaw (Fin n) k}) ⟨k, h⟩
  have := hp.lower_two (by simpa using h4) (by simpa using h6)
  rw [Fintype.card_fin] at this; omega

theorem S_six : S 6 = 10 :=
  le_antisymm (S_le hasLaw_6) (S_lower_two hasLaw_6 (by norm_num) (by norm_num))
theorem S_twelve : 15 ≤ S 12 ∧ S 12 ≤ 18 :=
  ⟨S_lower_four hasLaw_12 (by norm_num) (by norm_num), S_le hasLaw_12⟩
theorem S_fourteen : 18 ≤ S 14 ∧ S 14 ≤ 22 :=
  ⟨S_lower_two hasLaw_14 (by norm_num) (by norm_num), S_le hasLaw_14⟩

end PVGEight
