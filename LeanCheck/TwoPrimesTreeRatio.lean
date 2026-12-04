import LeanCheck.TwoPrimesExactTree

/-!
# TwoPrimes: the least cost of a tree of merges

Bases `l t >= 2` with no prime dividing all of them.  `rhoS l A B` is the number `rho(A, B)` of two sets of
bases and `rhoStar` the least number `R` for which there is a tree of merges with node numbers at most `R`.

* `block_or_pair`: for sets covering the bases, a tree with node numbers at most `t` has its leaves in one of
  the sets, or two different sets have `rho <= t`.  This gives the lower bound by a partition into sets with
  a common prime, and shows that a partition with all `rho > t` holds every such tree in one of its sets.
* `closure_unique`: a partition made by trees with node numbers at most `t` in which all `rho > t` is unique.
* `tree_or_stable`: for every `t` there is a tree with node numbers at most `t` and no common prime at its
  leaves, or a partition into sets with a common prime and all `rho > t`.
* `rhoStar_attained`, `one_lt_rhoStar`, `rhoStar_le_two`, `minimax`: the least cost exists, lies in `(1, 2]`
  and is the largest value of the least `rho` of two sets over such partitions.
* `never_empty_two_coprime`: the case of two coprime bases, with the ratio `2`.
* `window_at_rhoStar`, `never_empty_rhoStar`, `split_le_rhoStar`, `products_rhoStar`, `example_6_10_15`:
  the statements on the ratio in terms of `rhoStar`.

No theorem is assumed as a hypothesis, except that `exact_ratio` takes Evertse's theorem for its last part.
-/

namespace TwoPrimesTreeRatio

open Finset Real TwoPrimesDigits TwoPrimesBeyondGolden TwoPrimesNoCommonPrime TwoPrimesExactRatio
  TwoPrimesExactTree TwoPrimesSUnit

variable {s : ℕ}

/-- The least of `v_r(l i) / log (l i)` over a set. -/
noncomputable def expoS (l : Fin s → ℕ) (A : Finset (Fin s)) (r : ℕ) : ℝ :=
  if h : A.Nonempty then expoF l A h r else 0

/-- The number `rho(A, B)` of two sets of bases. -/
noncomputable def rhoS (l : Fin s → ℕ) (A B : Finset (Fin s)) : ℝ :=
  ∑ r ∈ primes l, max (expoS l A r) (expoS l B r) * log r

/-- One prime divides all the bases of the set. -/
def Common (l : Fin s → ℕ) (A : Finset (Fin s)) : Prop := ∃ r : ℕ, r.Prime ∧ ∀ i ∈ A, r ∣ l i

lemma leaves_ne (U : TwoPrimesNoCommonPrime.Tree s) : U.leaves.Nonempty := leaves_nonempty U

lemma expo_eq (l : Fin s → ℕ) (r : ℕ) :
    ∀ U : TwoPrimesNoCommonPrime.Tree s, U.expo l r = expoS l U.leaves r := by
  intro U
  rw [expoS, dif_pos (leaves_ne U)]
  induction U with
  | leaf i =>
    simp only [TwoPrimesNoCommonPrime.Tree.expo, expoF, TwoPrimesNoCommonPrime.Tree.leaves,
      inf'_singleton]
  | node A B ihA ihB =>
    change min (A.expo l r) (B.expo l r) = _
    rw [ihA, ihB]
    unfold expoF
    simp only [TwoPrimesNoCommonPrime.Tree.leaves]
    rw [inf'_union (leaves_ne A) (leaves_ne B)]

lemma rho_eq (l : Fin s → ℕ) (A B : TwoPrimesNoCommonPrime.Tree s) :
    rho l A B = rhoS l A.leaves B.leaves := by
  unfold rho rhoS
  exact sum_congr rfl fun r _ => by rw [expo_eq, expo_eq]

lemma gcd_one_iff (l : Fin s → ℕ) (U : TwoPrimesNoCommonPrime.Tree s) :
    U.gcdOf l = 1 ↔ ¬ Common l U.leaves := by
  constructor
  · rintro h ⟨r, hr, hd⟩
    have h1 := dvd_gcdOf U hd
    rw [h] at h1
    exact hr.one_lt.ne' (Nat.dvd_one.1 h1)
  · intro h
    by_contra hne
    obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd hne
    exact h ⟨r, hr, fun i hi => hd.trans (gcdOf_dvd U i hi)⟩

/-- Enlarging a set can only lower its numbers. -/
lemma expoS_anti {l : Fin s → ℕ} {A B : Finset (Fin s)} (hA : A.Nonempty) (h : A ⊆ B) (r : ℕ) :
    expoS l B r ≤ expoS l A r := by
  rw [expoS, expoS, dif_pos hA, dif_pos (hA.mono h)]
  exact le_inf' _ _ fun i hi => inf'_le (fun i => ((l i).factorization r : ℝ) / log (l i)) (h hi)

lemma rhoS_anti {l : Fin s → ℕ} {A B C D : Finset (Fin s)} (hC : C.Nonempty) (hD : D.Nonempty)
    (h1 : C ⊆ A) (h2 : D ⊆ B) : rhoS l A B ≤ rhoS l C D := by
  refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg r)
  exact max_le_max (expoS_anti hC h1 r) (expoS_anti hD h2 r)

/-- For sets which cover the bases, a tree lies in one of them or two of them have `rho <= t`. -/
theorem block_or_pair (l : Fin s → ℕ) (P : Finset (Finset (Fin s))) (hcov : ∀ i, ∃ A ∈ P, i ∈ A)
    (t : ℝ) : ∀ U : TwoPrimesNoCommonPrime.Tree s, U.CostLe l t →
      (∃ A ∈ P, U.leaves ⊆ A) ∨ ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ rhoS l A B ≤ t := by
  intro U
  induction U with
  | leaf i =>
    intro _
    obtain ⟨A, hA, hi⟩ := hcov i
    refine Or.inl ⟨A, hA, fun j hj => ?_⟩
    rw [TwoPrimesNoCommonPrime.Tree.leaves, mem_singleton] at hj
    rw [hj]; exact hi
  | node C D ihC ihD =>
    intro hc
    rcases ihC hc.1 with ⟨A, hA, hCA⟩ | h
    swap
    · exact Or.inr h
    rcases ihD hc.2.1 with ⟨B, hB, hDB⟩ | h
    swap
    · exact Or.inr h
    by_cases hAB : A = B
    · refine Or.inl ⟨A, hA, fun j hj => ?_⟩
      rw [TwoPrimesNoCommonPrime.Tree.leaves, mem_union] at hj
      rcases hj with h | h
      · exact hCA h
      · rw [hAB]; exact hDB h
    · refine Or.inr ⟨A, hA, B, hB, hAB, ?_⟩
      have h1 := rhoS_anti (l := l) (leaves_ne C) (leaves_ne D) hCA hDB
      rw [← rho_eq] at h1
      exact le_trans h1 hc.2.2

/-- **The lower bound of a partition.** -/
theorem partition_le (l : Fin s → ℕ) (P : Finset (Finset (Fin s))) (hcov : ∀ i, ∃ A ∈ P, i ∈ A)
    (hbad : ∀ A ∈ P, Common l A) (t : ℝ) (U : TwoPrimesNoCommonPrime.Tree s) (hG : U.gcdOf l = 1)
    (hU : U.CostLe l t) : ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ rhoS l A B ≤ t := by
  rcases block_or_pair l P hcov t U hU with ⟨A, hA, h⟩ | h
  · obtain ⟨r, hr, hd⟩ := hbad A hA
    exact absurd ⟨r, hr, fun i hi => hd i (h hi)⟩ ((gcd_one_iff l U).1 hG)
  · exact h

/-- There is a tree with node numbers at most `t` whose leaves have no common prime, or a partition into
sets with a common prime in which all `rho` are larger than `t`. -/
theorem tree_or_stable (l : Fin s → ℕ) (t : ℝ) (hl : ∀ i, 2 ≤ l i) :
    (∃ U : TwoPrimesNoCommonPrime.Tree s, U.gcdOf l = 1 ∧ U.CostLe l t) ∨
    ∃ P : Finset (Finset (Fin s)), (∀ A ∈ P, A.Nonempty ∧ Common l A) ∧ (∀ i, ∃ A ∈ P, i ∈ A) ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B ∧ t < rhoS l A B) := by
  classical
  have main : ∀ n : ℕ, ∀ P : Finset (Finset (Fin s)), P.card = n →
      (∀ A ∈ P, ∃ U : TwoPrimesNoCommonPrime.Tree s, U.leaves = A ∧ U.CostLe l t) →
      (∀ i, ∃ A ∈ P, i ∈ A) → (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) →
      (∃ U : TwoPrimesNoCommonPrime.Tree s, U.gcdOf l = 1 ∧ U.CostLe l t) ∨
      ∃ P : Finset (Finset (Fin s)), (∀ A ∈ P, A.Nonempty ∧ Common l A) ∧ (∀ i, ∃ A ∈ P, i ∈ A) ∧
        (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B ∧ t < rhoS l A B) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro P hn htree hcov hdisj
      by_cases hgood : ∃ A ∈ P, ¬ Common l A
      · obtain ⟨A, hA, hc⟩ := hgood
        obtain ⟨U, hU, hcost⟩ := htree A hA
        exact Or.inl ⟨U, (gcd_one_iff l U).2 (by rw [hU]; exact hc), hcost⟩
      push Not at hgood
      have hne : ∀ A ∈ P, A.Nonempty := fun A hA => by
        obtain ⟨U, hU, -⟩ := htree A hA
        rw [← hU]; exact leaves_ne U
      by_cases hpair : ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ rhoS l A B ≤ t
      · obtain ⟨A, hA, B, hB, hAB, hr⟩ := hpair
        obtain ⟨U, hU, hUc⟩ := htree A hA
        obtain ⟨V, hV, hVc⟩ := htree B hB
        set Q : Finset (Finset (Fin s)) := insert (A ∪ B) ((P.erase A).erase B) with hQ
        have hcard : Q.card < n := by
          have hBmem : B ∈ P.erase A := mem_erase.2 ⟨hAB.symm, hB⟩
          have h1 : ((P.erase A).erase B).card = P.card - 2 := by
            rw [card_erase_of_mem hBmem, card_erase_of_mem hA]
            omega
          have h2 : 2 ≤ P.card := by
            have h3 : ({A, B} : Finset (Finset (Fin s))) ⊆ P := by
              intro x hx
              rw [mem_insert, mem_singleton] at hx
              rcases hx with h | h <;> rw [h] <;> assumption
            have h4 := card_le_card h3
            rwa [card_pair hAB] at h4
          have h5 := card_insert_le (A ∪ B) ((P.erase A).erase B)
          rw [← hQ] at h5
          omega
        refine ih Q.card hcard Q rfl ?_ ?_ ?_
        · intro C hC
          rw [hQ, mem_insert] at hC
          rcases hC with h | h
          · refine ⟨.node U V, ?_, hUc, hVc, ?_⟩
            · rw [h, TwoPrimesNoCommonPrime.Tree.leaves, hU, hV]
            · rw [rho_eq, hU, hV]; exact hr
          · exact htree C (mem_of_mem_erase (mem_of_mem_erase h))
        · intro i
          obtain ⟨C, hC, hiC⟩ := hcov i
          by_cases h1 : C = A ∨ C = B
          · refine ⟨A ∪ B, by rw [hQ]; exact mem_insert_self _ _, ?_⟩
            rcases h1 with h | h
            · exact mem_union_left _ (h ▸ hiC)
            · exact mem_union_right _ (h ▸ hiC)
          · rw [not_or] at h1
            refine ⟨C, ?_, hiC⟩
            rw [hQ]
            exact mem_insert_of_mem (mem_erase.2 ⟨h1.2, mem_erase.2 ⟨h1.1, hC⟩⟩)
        · have hrest : ∀ D ∈ (P.erase A).erase B, Disjoint (A ∪ B) D := by
            intro D hD
            have hDB := ne_of_mem_erase hD
            have hDA := ne_of_mem_erase (mem_of_mem_erase hD)
            have hDP := mem_of_mem_erase (mem_of_mem_erase hD)
            rw [disjoint_union_left]
            exact ⟨hdisj A hA D hDP hDA.symm, hdisj B hB D hDP hDB.symm⟩
          intro C hC D hD hCD
          rw [hQ, mem_insert] at hC hD
          rcases hC with h1 | h1 <;> rcases hD with h2 | h2
          · exact absurd (h1.trans h2.symm) hCD
          · rw [h1]; exact hrest D h2
          · rw [h2]; exact (hrest C h1).symm
          · exact hdisj C (mem_of_mem_erase (mem_of_mem_erase h1)) D
              (mem_of_mem_erase (mem_of_mem_erase h2)) hCD
      · refine Or.inr ⟨P, fun A hA => ⟨hne A hA, hgood A hA⟩, hcov, fun A hA B hB hAB => ?_⟩
        refine ⟨hdisj A hA B hB hAB, ?_⟩
        by_contra h
        exact hpair ⟨A, hA, B, hB, hAB, not_lt.1 h⟩
  refine main _ (univ.image fun i : Fin s => ({i} : Finset (Fin s))) rfl ?_ ?_ ?_
  · intro A hA
    obtain ⟨i, -, rfl⟩ := mem_image.1 hA
    exact ⟨.leaf i, rfl, trivial⟩
  · intro i
    exact ⟨{i}, mem_image.2 ⟨i, mem_univ _, rfl⟩, mem_singleton_self _⟩
  · intro A hA B hB hAB
    obtain ⟨i, -, rfl⟩ := mem_image.1 hA
    obtain ⟨j, -, rfl⟩ := mem_image.1 hB
    rw [disjoint_singleton]
    exact fun h => hAB (by rw [h])

/-- **The closure does not depend on the choices.**  Two partitions whose sets are made by trees with node
numbers at most `t` and in which all `rho` are larger than `t` are equal. -/
theorem closure_unique (l : Fin s → ℕ) (t : ℝ) (P Q : Finset (Finset (Fin s)))
    (hP : ∀ A ∈ P, ∃ U : TwoPrimesNoCommonPrime.Tree s, U.leaves = A ∧ U.CostLe l t)
    (hQ : ∀ A ∈ Q, ∃ U : TwoPrimesNoCommonPrime.Tree s, U.leaves = A ∧ U.CostLe l t)
    (cP : ∀ i, ∃ A ∈ P, i ∈ A) (cQ : ∀ i, ∃ A ∈ Q, i ∈ A)
    (dP : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B ∧ t < rhoS l A B)
    (dQ : ∀ A ∈ Q, ∀ B ∈ Q, A ≠ B → Disjoint A B ∧ t < rhoS l A B) : P = Q := by
  have sub : ∀ (P Q : Finset (Finset (Fin s))),
      (∀ A ∈ P, ∃ U : TwoPrimesNoCommonPrime.Tree s, U.leaves = A ∧ U.CostLe l t) →
      (∀ i, ∃ A ∈ Q, i ∈ A) → (∀ A ∈ Q, ∀ B ∈ Q, A ≠ B → Disjoint A B ∧ t < rhoS l A B) →
      ∀ A ∈ P, ∃ B ∈ Q, A ⊆ B := by
    intro P Q hP cQ dQ A hA
    obtain ⟨U, hU, hc⟩ := hP A hA
    rcases block_or_pair l Q cQ t U hc with ⟨B, hB, h⟩ | ⟨B, hB, C, hC, hne, hr⟩
    · exact ⟨B, hB, hU ▸ h⟩
    · exact absurd (dQ B hB C hC hne).2 (not_lt.2 hr)
  have one : ∀ (P Q : Finset (Finset (Fin s))),
      (∀ A ∈ P, ∃ U : TwoPrimesNoCommonPrime.Tree s, U.leaves = A ∧ U.CostLe l t) →
      (∀ A ∈ Q, ∃ U : TwoPrimesNoCommonPrime.Tree s, U.leaves = A ∧ U.CostLe l t) →
      (∀ i, ∃ A ∈ P, i ∈ A) → (∀ i, ∃ A ∈ Q, i ∈ A) →
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B ∧ t < rhoS l A B) →
      (∀ A ∈ Q, ∀ B ∈ Q, A ≠ B → Disjoint A B ∧ t < rhoS l A B) → P ⊆ Q := by
    intro P Q hP hQ cP cQ dP dQ A hA
    obtain ⟨B, hB, hAB⟩ := sub P Q hP cQ dQ A hA
    obtain ⟨C, hC, hBC⟩ := sub Q P hQ cP dP B hB
    have hne : A.Nonempty := by
      obtain ⟨U, hU, -⟩ := hP A hA
      rw [← hU]; exact leaves_ne U
    have hAC : A = C := by
      by_contra h
      obtain ⟨i, hi⟩ := hne
      exact disjoint_left.1 (dP A hA C hC h).1 hi (hBC (hAB hi))
    have : A = B := Subset.antisymm hAB (hAC ▸ hBC)
    rw [this]; exact hB
  exact Subset.antisymm (one P Q hP hQ cP cQ dP dQ) (one Q P hQ hP cQ cP dQ dP)

/-! ## The least cost -/

/-- All the numbers `rho` of two sets of bases. -/
noncomputable def values (l : Fin s → ℕ) : Finset ℝ :=
  (univ ×ˢ univ).image fun p : Finset (Fin s) × Finset (Fin s) => rhoS l p.1 p.2

lemma rhoS_mem (l : Fin s → ℕ) (A B : Finset (Fin s)) : rhoS l A B ∈ values l :=
  mem_image.2 ⟨(A, B), mem_product.2 ⟨mem_univ _, mem_univ _⟩, rfl⟩

lemma costLe_mono {l : Fin s → ℕ} {a b : ℝ} (h : a ≤ b) :
    ∀ U : TwoPrimesNoCommonPrime.Tree s, U.CostLe l a → U.CostLe l b
  | .leaf _, _ => trivial
  | .node C D, hc => ⟨costLe_mono h C hc.1, costLe_mono h D hc.2.1, le_trans hc.2.2 h⟩

/-- A tree has its node numbers bounded by one of the values below the given bound. -/
lemma costLe_value {l : Fin s → ℕ} {t : ℝ} (C D : TwoPrimesNoCommonPrime.Tree s)
    (h : (TwoPrimesNoCommonPrime.Tree.node C D).CostLe l t) :
    ∃ w ∈ values l, w ≤ t ∧ (TwoPrimesNoCommonPrime.Tree.node C D).CostLe l w := by
  have main : ∀ U : TwoPrimesNoCommonPrime.Tree s, U.CostLe l t →
      ∀ w0 ∈ values l, w0 ≤ t → ∃ w ∈ values l, w ≤ t ∧ w0 ≤ w ∧ U.CostLe l w := by
    intro U
    induction U with
    | leaf i => exact fun _ w0 h0 h1 => ⟨w0, h0, h1, le_rfl, trivial⟩
    | node A B ihA ihB =>
      intro hc w0 h0 h1
      have hr : rho l A B ∈ values l := by rw [rho_eq]; exact rhoS_mem _ _ _
      have hm : max w0 (rho l A B) ∈ values l := by
        rcases max_choice w0 (rho l A B) with e | e <;> rw [e] <;> assumption
      obtain ⟨wA, a1, a2, a3, a4⟩ := ihA hc.1 _ hm (max_le h1 hc.2.2)
      obtain ⟨wB, b1, b2, b3, b4⟩ := ihB hc.2.1 wA a1 a2
      refine ⟨wB, b1, b2, le_trans (le_max_left _ _) (le_trans a3 b3), costLe_mono b3 A a4, b4, ?_⟩
      exact le_trans (le_max_right _ _) (le_trans a3 b3)
  have hr : rho l C D ∈ values l := by rw [rho_eq]; exact rhoS_mem _ _ _
  obtain ⟨w, h1, h2, -, h3⟩ := main _ h _ hr h.2.2
  exact ⟨w, h1, h2, h3⟩

/-- A tree with no common prime at its leaves is not a single base. -/
lemma not_leaf {l : Fin s → ℕ} (hl : ∀ i, 2 ≤ l i) (U : TwoPrimesNoCommonPrime.Tree s)
    (hG : U.gcdOf l = 1) : ∃ C D, U = .node C D := by
  cases U with
  | leaf i =>
    have h : l i = 1 := hG
    have := hl i
    omega
  | node C D => exact ⟨C, D, rfl⟩

lemma rhoS_le_two {l : Fin s → ℕ} (hl : ∀ i, 2 ≤ l i) {A B : Finset (Fin s)} (hA : A.Nonempty)
    (hB : B.Nonempty) : rhoS l A B ≤ 2 := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have h1 := sum_leaf hl a
  have h2 := sum_leaf hl b
  have h : rhoS l A B ≤ ∑ r ∈ primes l,
      ((TwoPrimesNoCommonPrime.Tree.leaf a).expo l r * log r
        + (TwoPrimesNoCommonPrime.Tree.leaf b).expo l r * log r) := by
    refine sum_le_sum fun r _ => ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg r)
    have ea : expoS l A r ≤ (TwoPrimesNoCommonPrime.Tree.leaf a).expo l r := by
      rw [expo_eq]
      exact expoS_anti (singleton_nonempty a) (singleton_subset_iff.2 ha) r
    have eb : expoS l B r ≤ (TwoPrimesNoCommonPrime.Tree.leaf b).expo l r := by
      rw [expo_eq]
      exact expoS_anti (singleton_nonempty b) (singleton_subset_iff.2 hb) r
    have na := expo_nonneg l r (.leaf a)
    have nb := expo_nonneg l r (.leaf b)
    exact max_le (by linarith) (by linarith)
  rw [sum_add_distrib, h1, h2] at h
  linarith

/-- With no common prime there is a tree with node numbers at most `2`. -/
lemma exists_tree_two {l : Fin s → ℕ} (hs : 1 ≤ s) (hl : ∀ i, 2 ≤ l i)
    (hco : ∀ r : ℕ, r.Prime → ∃ i, ¬ r ∣ l i) :
    ∃ U : TwoPrimesNoCommonPrime.Tree s, U.gcdOf l = 1 ∧ U.CostLe l 2 := by
  rcases tree_or_stable l 2 hl with h | ⟨P, hP, hcov, hst⟩
  · exact h
  exfalso
  obtain ⟨A, hA, -⟩ := hcov ⟨0, hs⟩
  obtain ⟨r, hr, hd⟩ := (hP A hA).2
  obtain ⟨i, hi⟩ := hco r hr
  obtain ⟨B, hB, hiB⟩ := hcov i
  have hAB : A ≠ B := fun h => hi (hd i (h ▸ hiB))
  have h1 := (hst A hA B hB hAB).2
  have h2 := rhoS_le_two hl (hP A hA).1 (hP B hB).1
  linarith

/-- The values which are the bound of some tree without a common prime. -/
noncomputable def good (l : Fin s → ℕ) : Finset ℝ := by
  classical
  exact (values l).filter fun w => ∃ U : TwoPrimesNoCommonPrime.Tree s, U.gcdOf l = 1 ∧ U.CostLe l w

lemma mem_good {l : Fin s → ℕ} {w : ℝ} : w ∈ good l ↔
    w ∈ values l ∧ ∃ U : TwoPrimesNoCommonPrime.Tree s, U.gcdOf l = 1 ∧ U.CostLe l w := by
  classical
  unfold good
  rw [mem_filter]

lemma good_of_tree {l : Fin s → ℕ} (hl : ∀ i, 2 ≤ l i) {t : ℝ} (U : TwoPrimesNoCommonPrime.Tree s)
    (hG : U.gcdOf l = 1) (hU : U.CostLe l t) : ∃ w ∈ good l, w ≤ t := by
  obtain ⟨C, D, rfl⟩ := not_leaf hl U hG
  obtain ⟨w, h1, h2, h3⟩ := costLe_value C D hU
  exact ⟨w, mem_good.2 ⟨h1, _, hG, h3⟩, h2⟩

/-- The bases are at least `2`, there is at least one and no prime divides all of them. -/
structure Family (l : Fin s → ℕ) : Prop where
  pos : 1 ≤ s
  two : ∀ i, 2 ≤ l i
  co : ∀ r : ℕ, r.Prime → ∃ i, ¬ r ∣ l i

lemma good_nonempty {l : Fin s → ℕ} (h : Family l) : (good l).Nonempty := by
  obtain ⟨U, hG, hU⟩ := exists_tree_two h.pos h.two h.co
  obtain ⟨w, hw, -⟩ := good_of_tree h.two U hG hU
  exact ⟨w, hw⟩

/-- **The least cost** of a tree of merges. -/
noncomputable def rhoStar (l : Fin s → ℕ) : ℝ := by
  classical
  exact if h : (good l).Nonempty then (good l).min' h else 0

lemma rhoStar_eq {l : Fin s → ℕ} (h : Family l) : rhoStar l = (good l).min' (good_nonempty h) := by
  unfold rhoStar
  rw [dif_pos (good_nonempty h)]

theorem rhoStar_attained {l : Fin s → ℕ} (h : Family l) :
    ∃ U : TwoPrimesNoCommonPrime.Tree s, U.gcdOf l = 1 ∧ U.CostLe l (rhoStar l) := by
  rw [rhoStar_eq h]
  exact (mem_good.1 (min'_mem _ (good_nonempty h))).2

theorem rhoStar_le {l : Fin s → ℕ} (h : Family l) {t : ℝ} (U : TwoPrimesNoCommonPrime.Tree s)
    (hG : U.gcdOf l = 1) (hU : U.CostLe l t) : rhoStar l ≤ t := by
  obtain ⟨w, hw, hwt⟩ := good_of_tree h.two U hG hU
  rw [rhoStar_eq h]
  exact le_trans (min'_le _ _ hw) hwt

theorem one_lt_rhoStar {l : Fin s → ℕ} (h : Family l) : 1 < rhoStar l := by
  obtain ⟨U, hG, hU⟩ := rhoStar_attained h
  exact one_lt_of_costLe h.two U hG hU

theorem rhoStar_le_two {l : Fin s → ℕ} (h : Family l) : rhoStar l ≤ 2 := by
  obtain ⟨U, hG, hU⟩ := exists_tree_two h.pos h.two h.co
  exact rhoStar_le h U hG hU

/-- **The minimax formula.**  Every partition into sets with a common prime has two sets with
`rho <= rhoStar`, and for one such partition all `rho` are at least `rhoStar`. -/
theorem minimax {l : Fin s → ℕ} (h : Family l) :
    (∀ P : Finset (Finset (Fin s)), (∀ i, ∃ A ∈ P, i ∈ A) → (∀ A ∈ P, Common l A) →
      ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ rhoS l A B ≤ rhoStar l) ∧
    ∃ P : Finset (Finset (Fin s)), (∀ A ∈ P, A.Nonempty ∧ Common l A) ∧ (∀ i, ∃ A ∈ P, i ∈ A) ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B ∧ rhoStar l ≤ rhoS l A B) := by
  classical
  constructor
  · intro P hcov hbad
    obtain ⟨U, hG, hU⟩ := rhoStar_attained h
    exact partition_le l P hcov hbad _ U hG hU
  · set low : Finset ℝ := (values l).filter fun w => w < rhoStar l with hlow
    obtain ⟨t, ht, htop⟩ : ∃ t : ℝ, t < rhoStar l ∧ ∀ w ∈ values l, w < rhoStar l → w ≤ t := by
      rcases low.eq_empty_or_nonempty with he | hne
      · refine ⟨rhoStar l - 1, by linarith, fun w hw hlt => ?_⟩
        have : w ∈ low := by rw [hlow]; exact mem_filter.2 ⟨hw, hlt⟩
        rw [he] at this
        exact absurd this (notMem_empty w)
      · refine ⟨low.max' hne, ?_, fun w hw hlt => le_max' low w (by
          rw [hlow]; exact mem_filter.2 ⟨hw, hlt⟩)⟩
        have h1 := max'_mem low hne
        have h2 : low.max' hne ∈ (values l).filter fun w => w < rhoStar l := by rwa [← hlow]
        exact (mem_filter.1 h2).2
    rcases tree_or_stable l t h.two with ⟨U, hG, hU⟩ | ⟨P, hP, hcov, hst⟩
    · exact absurd (rhoStar_le h U hG hU) (not_le.2 ht)
    refine ⟨P, hP, hcov, fun A hA B hB hAB => ⟨(hst A hA B hB hAB).1, ?_⟩⟩
    by_contra hlt
    have h1 := htop _ (rhoS_mem l A B) (not_le.1 hlt)
    exact absurd (hst A hA B hB hAB).2 (not_lt.2 h1)

/-! ## The statements on the ratio -/

/-- Above the ratio every late interval holds a digit change and a non-zero digit. -/
theorem window_at_rhoStar {l : Fin s → ℕ} (h : Family l) (P : ℝ) (hP : ∀ i, (l i : ℝ) ≤ P) (ξ Y : ℝ)
    (hY : 0 ≤ Y) (hdist : ∀ z : ℤ, exp (-Y) ≤ |ξ - z / (Lc l : ℝ)|) :
    (∃ i j, 1 ≤ j ∧ digit (l i) ξ j ≠ digit (l i) ξ (j + 1) ∧ Y < (j : ℝ) * log (l i) ∧
        (j : ℝ) * log (l i) ≤ rhoStar l * Y + log (2 * P * (Lc l : ℝ))) ∧
    (∃ i j, 1 ≤ j ∧ digit (l i) ξ j ≠ 0 ∧ Y < (j : ℝ) * log (l i) ∧
        (j : ℝ) * log (l i) ≤ rhoStar l * Y + log (2 * P * (Lc l : ℝ))) := by
  obtain ⟨U, hG, hU⟩ := rhoStar_attained h
  obtain ⟨⟨i, -, j, h1⟩, ⟨i', -, j', h2⟩⟩ :=
    merge_window_digits l h.two U hG _ hU P hP ξ Y hY hdist
  exact ⟨⟨i, j, h1⟩, ⟨i', j', h2⟩⟩

/-- At the ratio no non-integer has arbitrarily late empty intervals. -/
theorem never_empty_rhoStar {l : Fin s → ℕ} (h : Family l) (ξ : ℝ) (hξ : ∀ z : ℤ, ξ ≠ z) :
    ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ¬ Empty l ξ Y (rhoStar l * Y) := by
  obtain ⟨U, hG, hU⟩ := rhoStar_attained h
  exact never_empty_at l h.two U hG _ hU ξ hξ

/-- Every split is at most the ratio. -/
theorem split_le_rhoStar {l : Fin s → ℕ} (h : Family l) (A B : Finset (Fin s)) (hA : A.Nonempty)
    (hB : B.Nonempty) (hAB : A ∪ B = univ) (hcA : Common l A) (hcB : Common l B) :
    lam l A hA + lam l B hB ≤ rhoStar l := by
  obtain ⟨rA, hrA, hdA⟩ := hcA
  obtain ⟨rB, hrB, hdB⟩ := hcB
  obtain ⟨U, hG, hU⟩ := rhoStar_attained h
  exact split_le l h.two h.co A B hA hB hAB hrA hdA hrB hdB U hG _ hU

/-- **The exact ratio** when the ratio of the trees is the value of a split. -/
theorem exact_ratio {l : Fin s → ℕ} (h : Family l) (hE : EvertseCor1 (primes l))
    (A B : Finset (Fin s)) (hA : A.Nonempty) (hB : B.Nonempty) (hAB : A ∪ B = univ)
    (hcA : Common l A) (hcB : Common l B) (heq : rhoStar l = lam l A hA + lam l B hB) :
    (∀ ξ : ℝ, (∀ z : ℤ, ξ ≠ z) → ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ¬ Empty l ξ Y (rhoStar l * Y)) ∧
    ∀ R : ℝ, R < rhoStar l →
      {ξ : ℝ | ∀ N : ℝ, ∃ Y : ℝ, N ≤ Y ∧ Empty l ξ Y (R * Y)} ∈ residual ℝ := by
  obtain ⟨rA, hrA, hdA⟩ := hcA
  obtain ⟨rB, hrB, hdB⟩ := hcB
  refine ⟨fun ξ hξ => never_empty_rhoStar h ξ hξ, fun R hR => ?_⟩
  exact residual_of_split l h.two hE A B hA hB h.co hAB hrA hdA hrB hdB R (heq ▸ hR)

/-- **Products.**  The ratio of the trees of the bases `prod_(j != i) q j`. -/
theorem products_rhoStar (n : ℕ) (hn : 1 ≤ n) (q p : Fin (n + 1) → ℕ) (hq : ∀ j, 2 ≤ q j)
    (hmono : StrictMono q) (hco : Pairwise fun a b => Nat.Coprime (q a) (q b))
    (hp : ∀ i, p i = ∏ j ∈ univ.erase i, q j) :
    Family p ∧ rhoStar p = 1 + log (q (Fin.last n)) / log (p 0) ∧
    ∃ (A B : Finset (Fin (n + 1))) (hA : A.Nonempty) (hB : B.Nonempty), A ∪ B = univ ∧
      Common p A ∧ Common p B ∧ rhoStar p = lam p A hA + lam p B hB := by
  obtain ⟨h2, hnod, T, hG, hT, A, B, hA, hB, hAB, hcA, hcB, hval⟩ :=
    products_exact n hn q p hq hmono hco hp
  have hF : Family p := ⟨by omega, h2, hnod⟩
  have heq : rhoStar p = 1 + log (q (Fin.last n)) / log (p 0) := by
    refine le_antisymm (rhoStar_le hF T hG hT) ?_
    rw [← hval]
    exact split_le_rhoStar hF A B hA hB hAB hcA hcB
  exact ⟨hF, heq, A, B, hA, hB, hAB, hcA, hcB, by rw [heq, hval]⟩

/-- The bases `15`, `10`, `6`. -/
theorem example_6_10_15 : rhoStar ![15, 10, 6] = 1 + log 5 / log 15 := by
  have hq : ∀ j : Fin 3, 2 ≤ (![2, 3, 5] : Fin 3 → ℕ) j := by decide
  have hmono : StrictMono (![2, 3, 5] : Fin 3 → ℕ) := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> decide
  have hco : Pairwise fun a b => Nat.Coprime ((![2, 3, 5] : Fin 3 → ℕ) a) ((![2, 3, 5] : Fin 3 → ℕ) b) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | (simp; norm_num)
  have hp : ∀ i : Fin 3, (![15, 10, 6] : Fin 3 → ℕ) i = ∏ j ∈ univ.erase i, (![2, 3, 5] : Fin 3 → ℕ) j := by
    decide
  have h := (products_rhoStar 2 (by norm_num) ![2, 3, 5] ![15, 10, 6] hq hmono hco hp).2.1
  rw [h]
  have e1 : (![2, 3, 5] : Fin 3 → ℕ) (Fin.last 2) = 5 := rfl
  have e2 : (![15, 10, 6] : Fin 3 → ℕ) 0 = 15 := rfl
  rw [e1, e2]
  norm_num

/-- **Two coprime bases:** for a non-integer no late interval `(Y, 2 Y]` is empty. -/
theorem never_empty_two_coprime (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q) (ξ : ℝ)
    (hξ : ∀ z : ℤ, ξ ≠ z) : ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ¬ Empty ![p, q] ξ Y (2 * Y) := by
  have hl : ∀ i : Fin 2, 2 ≤ (![p, q] : Fin 2 → ℕ) i := by
    intro i
    fin_cases i <;> simpa
  refine never_empty_at ![p, q] hl (.node (.leaf 0) (.leaf 1)) ?_ 2 ⟨trivial, trivial, ?_⟩ ξ hξ
  · change Nat.gcd ((![p, q] : Fin 2 → ℕ) 0) ((![p, q] : Fin 2 → ℕ) 1) = 1
    simpa using hpq
  · rw [rho_eq]
    exact rhoS_le_two hl (leaves_ne _) (leaves_ne _)

end TwoPrimesTreeRatio
