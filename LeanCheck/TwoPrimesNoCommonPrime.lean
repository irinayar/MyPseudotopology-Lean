import LeanCheck.TwoPrimesSeveralGolden

/-!
# TwoPrimes: bases with no common prime

The bases `l t` are any integers at least `2`; they need not be coprime in pairs.

* `count_lower`, `count_lower_digits`: if no prime divides all the bases, then the digit changes, and
  the non-zero digits, among the first `n` places of all the bases number at least
  `log n / log κ - C`, where `κ > 1` satisfies `κ ^ s = κ ^ (s - 1) + 1`.
* `residual_of_common_prime`: if a prime divides all the bases and `f` tends to infinity, then outside a
  set of the first category there are arbitrarily large `n` with both sums at most `f n`.
* `merge_window`, `merge_window_digits`: along a binary tree of the bases with greatest common divisor `1`
  there is an elementary effective ratio for the intervals which must hold a mark.

No theorem is assumed as a hypothesis.
-/

namespace TwoPrimesNoCommonPrime

open Finset Real Filter TwoPrimesDigits TwoPrimesBeyondGolden

/-! ## Rationals with given denominators -/

/-- `x` is an integer multiple of `1 / d`. -/
def InLat (d : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, x * (d : ℚ) = z

lemma InLat.mono {d e : ℕ} {x : ℚ} (h : InLat d x) (hde : d ∣ e) : InLat e x := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨c, rfl⟩ := hde
  refine ⟨z * c, ?_⟩
  push_cast
  rw [← mul_assoc, hz]

lemma InLat.sub {d : ℕ} {x y : ℚ} (hx : InLat d x) (hy : InLat d y) : InLat d (x - y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a - b, ?_⟩
  push_cast
  rw [sub_mul, ha, hb]

/-- Bezout: two lattices meet in the lattice of the greatest common divisor. -/
lemma InLat.gcd {L a b : ℕ} {x : ℚ} (ha : InLat (L * a) x) (hb : InLat (L * b) x) :
    InLat (L * Nat.gcd a b) x := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine ⟨u * Nat.gcdA a b + v * Nat.gcdB a b, ?_⟩
  have h : ((Nat.gcd a b : ℕ) : ℚ) = (a : ℚ) * (Nat.gcdA a b : ℚ) + (b : ℚ) * (Nat.gcdB a b : ℚ) := by
    have := Nat.gcd_eq_gcd_ab a b
    exact_mod_cast this
  push_cast at hu hv ⊢
  rw [h, ← hu, ← hv]
  ring

lemma InLat.finset_gcd {ι : Type*} {L : ℕ} {x : ℚ} (S : Finset ι) (a : ι → ℕ) (hS : S.Nonempty)
    (h : ∀ i ∈ S, InLat (L * a i) x) : InLat (L * S.gcd a) x := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton i =>
    have := h i (mem_singleton_self i)
    rwa [Finset.gcd_singleton, normalize_eq]
  | cons i S hi hS ih =>
    rw [cons_eq_insert, Finset.gcd_insert]
    exact InLat.gcd (h i (mem_cons_self _ _)) (ih fun j hj => h j (mem_cons_of_mem hj))

/-- A non-zero multiple of `1 / d` is at least `1 / d` in absolute value. -/
lemma InLat.one_le {d : ℕ} {x : ℚ} (h : InLat d x) (hx : x ≠ 0) (hd : d ≠ 0) :
    1 ≤ |(x : ℝ)| * d := by
  obtain ⟨z, hz⟩ := h
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hz
    exact (mul_ne_zero hx hd') hz
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
  have h2 : (x : ℝ) * (d : ℝ) = (z : ℝ) := by exact_mod_cast hz
  rwa [← h2, abs_mul, Nat.abs_cast] at h1

/-- The common denominator of the repeated tails. -/
def Lc {s : ℕ} (l : Fin s → ℕ) : ℕ := univ.lcm fun t => l t - 1

lemma Lc_ne_zero {s : ℕ} (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) : Lc l ≠ 0 := by
  unfold Lc
  rw [Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨t, -, ht⟩
  have := hl t
  omega

lemma inLat_approx {s : ℕ} (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) {ξ : ℝ} (t : Fin s) {α : ℕ → ℚ}
    (h : Approx (l t) ξ α) (k : ℕ) : InLat (Lc l * l t ^ k) (α k) := by
  obtain ⟨r, hr⟩ := h.num k
  have h1 : 1 ≤ l t := le_trans one_le_two (hl t)
  have hbase : InLat (l t ^ k * (l t - 1)) (α k) := by
    refine ⟨r, ?_⟩
    have hq : (2 : ℚ) ≤ l t := by exact_mod_cast hl t
    have h2 : (l t : ℚ) - 1 ≠ 0 := by
      intro h0; linarith
    have h3 : (l t : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by intro h0; linarith)
    rw [hr, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1, Nat.cast_one,
      div_mul_cancel₀ _ (mul_ne_zero h3 h2)]
  refine hbase.mono ?_
  rw [mul_comm]
  exact mul_dvd_mul_right (Finset.dvd_lcm (f := fun t => l t - 1) (mem_univ t)) _

/-! ## The tree of merges -/

/-- A binary tree whose leaves are bases. -/
inductive Tree (s : ℕ) where
  | leaf : Fin s → Tree s
  | node : Tree s → Tree s → Tree s

variable {s : ℕ}

/-- The bases at the leaves. -/
def Tree.leaves : Tree s → Finset (Fin s)
  | .leaf i => {i}
  | .node A B => A.leaves ∪ B.leaves

/-- The greatest common divisor of a number attached to each leaf. -/
def Tree.gcdOf (a : Fin s → ℕ) : Tree s → ℕ
  | .leaf i => a i
  | .node A B => Nat.gcd (A.gcdOf a) (B.gcdOf a)

/-- The least of `v_r(p) / log p` over the leaves. -/
noncomputable def Tree.expo (l : Fin s → ℕ) : Tree s → ℕ → ℝ
  | .leaf i, r => ((l i).factorization r : ℝ) / log (l i)
  | .node A B, r => min (A.expo l r) (B.expo l r)

/-- The primes of all the bases. -/
def primes (l : Fin s → ℕ) : Finset ℕ := (∏ i, l i).primeFactors

/-- The number `ρ(A, B)` of a node. -/
noncomputable def rho (l : Fin s → ℕ) (A B : Tree s) : ℝ :=
  ∑ r ∈ primes l, max (A.expo l r) (B.expo l r) * log r

/-- Every node of the tree has `ρ(A, B) ≤ R`. -/
def Tree.CostLe (l : Fin s → ℕ) (R : ℝ) : Tree s → Prop
  | .leaf _ => True
  | .node A B => A.CostLe l R ∧ B.CostLe l R ∧ rho l A B ≤ R

lemma gcdOf_ne_zero {a : Fin s → ℕ} (ha : ∀ i, a i ≠ 0) : ∀ T : Tree s, T.gcdOf a ≠ 0
  | .leaf i => ha i
  | .node A B => by
    intro h
    exact gcdOf_ne_zero ha A (Nat.gcd_eq_zero_iff.1 h).1

lemma gcdOf_dvd {a : Fin s → ℕ} : ∀ T : Tree s, ∀ i ∈ T.leaves, T.gcdOf a ∣ a i
  | .leaf j, i, hi => by
    rw [Tree.leaves, mem_singleton] at hi
    rw [hi]
    exact dvd_rfl
  | .node A B, i, hi => by
    rw [Tree.leaves, mem_union] at hi
    rcases hi with h | h
    · exact (Nat.gcd_dvd_left _ _).trans (gcdOf_dvd A i h)
    · exact (Nat.gcd_dvd_right _ _).trans (gcdOf_dvd B i h)

lemma dvd_gcdOf {a : Fin s → ℕ} {d : ℕ} : ∀ T : Tree s, (∀ i ∈ T.leaves, d ∣ a i) → d ∣ T.gcdOf a
  | .leaf j, h => h j (by rw [Tree.leaves, mem_singleton])
  | .node A B, h => Nat.dvd_gcd
      (dvd_gcdOf A fun i hi => h i (by rw [Tree.leaves, mem_union]; exact Or.inl hi))
      (dvd_gcdOf B fun i hi => h i (by rw [Tree.leaves, mem_union]; exact Or.inr hi))

/-- If the bases at the leaves have no common prime, neither have their powers. -/
lemma gcdOf_pow {l : Fin s → ℕ} (k : Fin s → ℕ) (T : Tree s)
    (hG : T.gcdOf l = 1) : T.gcdOf (fun i => l i ^ k i) = 1 := by
  by_contra h
  obtain ⟨r, hr, hdvd⟩ := Nat.exists_prime_and_dvd h
  have : r ∣ T.gcdOf l := dvd_gcdOf T fun i hi =>
    hr.dvd_of_dvd_pow (hdvd.trans (gcdOf_dvd (a := fun i => l i ^ k i) T i hi))
  rw [hG] at this
  exact hr.one_lt.ne' (Nat.dvd_one.1 this)

lemma factorization_gcdOf_le {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) (k : Fin s → ℕ) {Y : ℝ} (hY : 0 ≤ Y)
    (hk : ∀ i, (k i : ℝ) * log (l i) ≤ Y) (r : ℕ) :
    ∀ T : Tree s, ((T.gcdOf (fun i => l i ^ k i)).factorization r : ℝ) ≤ Y * T.expo l r
  | .leaf i => by
    have hL : 0 < log (l i) := log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
    simp only [Tree.gcdOf, Tree.expo]
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul, mul_div_assoc',
      le_div_iff₀ hL]
    have := mul_le_mul_of_nonneg_right (hk i) (Nat.cast_nonneg (α := ℝ) ((l i).factorization r))
    linarith [this]
  | .node A B => by
    have hne : ∀ i : Fin s, l i ^ k i ≠ 0 := fun i => pow_ne_zero _ (by have := hl i; omega)
    have h := Nat.factorization_gcd (gcdOf_ne_zero hne A) (gcdOf_ne_zero hne B)
    simp only [Tree.gcdOf, Tree.expo]
    rw [h, Finsupp.inf_apply, mul_min_of_nonneg _ _ hY]
    refine le_min ?_ ?_
    · exact le_trans (by exact_mod_cast min_le_left _ _) (factorization_gcdOf_le hl k hY hk r A)
    · exact le_trans (by exact_mod_cast min_le_right _ _) (factorization_gcdOf_le hl k hY hk r B)

lemma primeFactors_gcdOf {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) (k : Fin s → ℕ) :
    ∀ T : Tree s, (T.gcdOf (fun i => l i ^ k i)).primeFactors ⊆ primes l := by
  intro T r hr
  rw [Nat.mem_primeFactors] at hr
  have hprod : (∏ i, l i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by have := hl i; omega
  have hne : ∃ i, i ∈ T.leaves := by
    induction T with
    | leaf i => exact ⟨i, by rw [Tree.leaves, mem_singleton]⟩
    | node A B ihA _ =>
      have hAne : ∃ i, i ∈ A.leaves := by
        clear hr ihA
        induction A with
        | leaf i => exact ⟨i, by rw [Tree.leaves, mem_singleton]⟩
        | node C D ihC _ =>
          obtain ⟨i, hi⟩ := ihC
          exact ⟨i, by rw [Tree.leaves, mem_union]; exact Or.inl hi⟩
      obtain ⟨i, hi⟩ := hAne
      exact ⟨i, by rw [Tree.leaves, mem_union]; exact Or.inl hi⟩
  obtain ⟨i, hi⟩ := hne
  have h1 : r ∣ l i := hr.1.dvd_of_dvd_pow
    (hr.2.1.trans (gcdOf_dvd (a := fun i => l i ^ k i) T i hi))
  rw [primes, Nat.mem_primeFactors]
  exact ⟨hr.1, h1.trans (dvd_prod_of_mem l (mem_univ i)), hprod⟩

/-- The least common multiple of the two greatest common divisors is at most `exp (ρ(A, B) Y)`. -/
lemma log_lcm_le {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) (k : Fin s → ℕ) {Y : ℝ} (hY : 0 ≤ Y)
    (hk : ∀ i, (k i : ℝ) * log (l i) ≤ Y) (A B : Tree s) :
    log (Nat.lcm (A.gcdOf fun i => l i ^ k i) (B.gcdOf fun i => l i ^ k i)) ≤ rho l A B * Y := by
  have hne : ∀ i : Fin s, l i ^ k i ≠ 0 := fun i => pow_ne_zero _ (by have := hl i; omega)
  set a := A.gcdOf (fun i => l i ^ k i) with ha
  set b := B.gcdOf (fun i => l i ^ k i) with hb
  have ha0 : a ≠ 0 := gcdOf_ne_zero hne A
  have hb0 : b ≠ 0 := gcdOf_ne_zero hne B
  rw [log_nat_eq_sum_factorization, rho, sum_mul]
  have hsupp : (Nat.lcm a b).factorization.support ⊆ primes l := by
    rw [Nat.support_factorization]
    intro r hr
    rw [Nat.mem_primeFactors] at hr
    have h2 : r ∣ a * b := hr.2.1.trans (Nat.lcm_dvd_mul a b)
    rcases (Nat.Prime.dvd_mul hr.1).1 h2 with h | h
    · exact primeFactors_gcdOf hl k A (Nat.mem_primeFactors.2 ⟨hr.1, h, ha0⟩)
    · exact primeFactors_gcdOf hl k B (Nat.mem_primeFactors.2 ⟨hr.1, h, hb0⟩)
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun r _ => by simp)]
  refine sum_le_sum fun r hr => ?_
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hlogr : 0 ≤ log (r : ℝ) := log_nonneg (by exact_mod_cast hrp.one_lt.le)
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ hlogr
  rw [Nat.factorization_lcm ha0 hb0, Finsupp.sup_apply, Nat.cast_max, mul_comm (max _ _),
    mul_max_of_nonneg _ _ hY]
  exact max_le_max (factorization_gcdOf_le hl k hY hk r A) (factorization_gcdOf_le hl k hY hk r B)

/-- Two single bases have `ρ ≥ 1`. -/
lemma one_le_rho_leaves {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) (i j : Fin s) :
    1 ≤ rho l (.leaf i) (.leaf j) := by
  have hprod : (∏ i, l i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by have := hl i; omega
  have hL : 0 < log (l i) := log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
  have hsupp : (l i).factorization.support ⊆ primes l := by
    rw [Nat.support_factorization]
    exact Nat.primeFactors_mono (dvd_prod_of_mem l (mem_univ i)) hprod
  have h1 : ∑ r ∈ primes l, ((l i).factorization r : ℝ) / log (l i) * log r = 1 := by
    have h2 := log_nat_eq_sum_factorization (l i)
    rw [Finsupp.sum_of_support_subset _ hsupp _ (fun r _ => by simp)] at h2
    simp only [div_mul_eq_mul_div]
    rw [← sum_div, ← h2, div_self hL.ne']
  rw [← h1, rho]
  refine sum_le_sum fun r hr => ?_
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (log_nonneg (by exact_mod_cast hrp.one_lt.le))

/-- A tree with a node, all of whose nodes have `ρ ≤ R`, has `R ≥ 1`. -/
lemma one_le_of_costLe {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) {R : ℝ} :
    ∀ T : Tree s, T.CostLe l R → (∃ i, T = .leaf i) ∨ 1 ≤ R := by
  intro T
  induction T with
  | leaf i => exact fun _ => Or.inl ⟨i, rfl⟩
  | node A B ihA ihB =>
    intro h
    right
    rcases ihA h.1 with ⟨i, hi⟩ | h1
    · rcases ihB h.2.1 with ⟨j, hj⟩ | h2
      · have h3 := h.2.2
        rw [hi, hj] at h3
        exact le_trans (one_le_rho_leaves hl i j) h3
      · exact h2
    · exact h1

/-- **An elementary effective ratio** along a tree of merges. -/
theorem merge_window (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (T : Tree s) (hG : T.gcdOf l = 1) (R : ℝ)
    (hR : T.CostLe l R) (P : ℝ) (hP : ∀ i, (l i : ℝ) ≤ P)
    (ξ : ℝ) (α : Fin s → ℕ → ℚ) (hα : ∀ t, Approx (l t) ξ (α t)) (Y : ℝ) (hY : 0 ≤ Y)
    (hdist : ∀ z : ℤ, exp (-Y) ≤ |ξ - z / (Lc l : ℝ)|) :
    ∃ i ∈ T.leaves, ∃ j, IsMark (α i) j ∧ Y < (j : ℝ) * log (l i) ∧
      (j : ℝ) * log (l i) ≤ R * Y + log (2 * P * (Lc l : ℝ)) := by
  by_contra hcon
  push Not at hcon
  cases T with
  | leaf i =>
    have h1 : l i = 1 := hG
    have := hl i
    omega
  | node A0 B0 =>
  have hR1 : 1 ≤ R := by
    rcases one_le_of_costLe hl _ hR with ⟨i, hi⟩ | h
    · cases hi
    · exact h
  set c0 : ℝ := log (2 * P * (Lc l : ℝ)) with hc0
  have hlR : ∀ i, (2 : ℝ) ≤ l i := fun i => by exact_mod_cast hl i
  have hL1 : (1 : ℝ) ≤ Lc l := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Lc_ne_zero l hl)
  obtain ⟨i0⟩ : Nonempty (Fin s) := by
    have hex : ∀ T : Tree s, Nonempty (Fin s) := fun T => by
      induction T with
      | leaf i => exact ⟨i⟩
      | node _ _ ih _ => exact ih
    exact hex A0
  have hP2 : 2 ≤ P := le_trans (hlR i0) (hP i0)
  have h4 : 4 ≤ 2 * P * (Lc l : ℝ) := by
    have h := le_mul_of_one_le_right (show 0 ≤ 2 * P by linarith) hL1
    linarith
  have hexpc0 : exp c0 = 2 * P * (Lc l : ℝ) := by rw [hc0, exp_log (by linarith)]
  have hc00 : 0 ≤ c0 := log_nonneg (by linarith)
  have hlog : ∀ i, 0 < log (l i) := fun i => log_pos (by have := hlR i; linarith)
  classical
  set k : Fin s → ℕ := fun i => Nat.findGreatest
    (fun j => (j = 0 ∨ IsMark (α i) j) ∧ (j : ℝ) * log (l i) ≤ Y) ⌊Y / log (l i)⌋₊ with hk
  have kspec : ∀ i, (k i : ℝ) * log (l i) ≤ Y := by
    intro i
    have h0 : (0 = 0 ∨ IsMark (α i) 0) ∧ ((0 : ℕ) : ℝ) * log (l i) ≤ Y :=
      ⟨Or.inl rfl, by rw [Nat.cast_zero, zero_mul]; exact hY⟩
    exact (Nat.findGreatest_spec
      (P := fun j => (j = 0 ∨ IsMark (α i) j) ∧ (j : ℝ) * log (l i) ≤ Y) (Nat.zero_le _) h0).2
  have kmax : ∀ i j, IsMark (α i) j → (j : ℝ) * log (l i) ≤ Y → j ≤ k i := by
    intro i j hj hle
    refine Nat.le_findGreatest (Nat.le_floor ?_) ⟨Or.inr hj, hle⟩
    rw [le_div_iff₀ (hlog i)]
    exact hle
  set E : ℝ := exp (-(R * Y)) / (2 * (Lc l : ℝ)) with hE
  have hclose : ∀ i ∈ (Tree.node A0 B0).leaves, |ξ - (α i (k i) : ℝ)| < 2 * E ∧
      |ξ - (α i (k i) : ℝ)| ≤ E := by
    intro i hi
    set V : ℕ := ⌊exp (R * Y + c0)⌋₊ + 1 with hV
    have hRY : 0 ≤ R * Y + c0 := add_nonneg (mul_nonneg (by linarith) hY) hc00
    have h1 : 1 ≤ exp (R * Y + c0) := one_le_exp hRY
    have hV2 : 2 ≤ V := by
      have : 1 ≤ ⌊exp (R * Y + c0)⌋₊ := Nat.le_floor (by exact_mod_cast h1)
      omega
    have hVR : exp (R * Y + c0) < (V : ℝ) := by
      rw [hV, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have h2 := close_of_no_mark (hl i) (hα i) (k := k i) hV2 (fun j hj hlt => by
      have h3 : l i ^ j ≤ ⌊exp (R * Y + c0)⌋₊ := by omega
      have h4' : (l i : ℝ) ^ j ≤ exp (R * Y + c0) := by
        have h5 : ((l i ^ j : ℕ) : ℝ) ≤ (⌊exp (R * Y + c0)⌋₊ : ℝ) := by exact_mod_cast h3
        rw [Nat.cast_pow] at h5
        exact le_trans h5 (Nat.floor_le (exp_pos _).le)
      have h6 : (j : ℝ) * log (l i) ≤ R * Y + c0 := by
        have h7 := log_le_log (pow_pos (by have := hlR i; linarith) _) h4'
        rwa [log_pow, log_exp] at h7
      refine kmax i j hj ?_
      by_contra h
      exact absurd (hcon i hi j hj (not_le.1 h)) (not_lt.2 h6))
    have h8 : (l i : ℝ) / V ≤ P / exp (R * Y + c0) :=
      div_le_div₀ (by linarith) (hP i) (exp_pos _) hVR.le
    have h9 : P / exp (R * Y + c0) = E := by
      rw [hE, exp_add, hexpc0, exp_neg]
      have : P ≠ 0 := by linarith
      have : (Lc l : ℝ) ≠ 0 := by linarith
      field_simp
    have h10 : |ξ - (α i (k i) : ℝ)| ≤ E := le_trans h2 (h9 ▸ h8)
    have hE0 : 0 < E := div_pos (exp_pos _) (by linarith)
    exact ⟨by linarith, h10⟩
  have hne : ∀ i : Fin s, l i ^ k i ≠ 0 := fun i => pow_ne_zero _ (by have := hl i; omega)
  -- all the approximants below a node are equal
  have hmerge : ∀ U : Tree s, U.CostLe l R → U.leaves ⊆ (Tree.node A0 B0).leaves →
      ∃ β : ℚ, (∀ i ∈ U.leaves, α i (k i) = β) ∧
        InLat (Lc l * U.gcdOf (fun i => l i ^ k i)) β ∧ |ξ - (β : ℝ)| ≤ E := by
    intro U
    induction U with
    | leaf i =>
      intro _ hsub
      refine ⟨α i (k i), fun j hj => ?_, inLat_approx l hl i (hα i) (k i),
        (hclose i (hsub (by rw [Tree.leaves, mem_singleton]))).2⟩
      rw [Tree.leaves, mem_singleton] at hj
      rw [hj]
    | node A B ihA ihB =>
      intro hcost hsub
      obtain ⟨a, ha1, ha2, ha3⟩ := ihA hcost.1
        (fun i hi => hsub (by rw [Tree.leaves, mem_union]; exact Or.inl hi))
      obtain ⟨b, hb1, hb2, hb3⟩ := ihB hcost.2.1
        (fun i hi => hsub (by rw [Tree.leaves, mem_union]; exact Or.inr hi))
      set ga := A.gcdOf (fun i => l i ^ k i) with hga
      set gb := B.gcdOf (fun i => l i ^ k i) with hgb
      have hga0 : ga ≠ 0 := gcdOf_ne_zero hne A
      have hgb0 : gb ≠ 0 := gcdOf_ne_zero hne B
      have hab : a = b := by
        by_contra hab
        have hlat : InLat (Lc l * Nat.lcm ga gb) (a - b) :=
          InLat.sub (ha2.mono (mul_dvd_mul_left _ (Nat.dvd_lcm_left _ _)))
            (hb2.mono (mul_dvd_mul_left _ (Nat.dvd_lcm_right _ _)))
        have hm0 : Nat.lcm ga gb ≠ 0 := Nat.lcm_ne_zero hga0 hgb0
        have h1 := hlat.one_le (sub_ne_zero.2 hab) (mul_ne_zero (Lc_ne_zero l hl) hm0)
        have hmpos : (0 : ℝ) < Nat.lcm ga gb := by exact_mod_cast Nat.pos_of_ne_zero hm0
        have hm : (Nat.lcm ga gb : ℝ) ≤ exp (R * Y) := by
          have h2 := le_trans (log_lcm_le hl k hY kspec A B)
            (mul_le_mul_of_nonneg_right hcost.2.2 hY)
          rw [← exp_log hmpos]
          exact exp_le_exp.2 h2
        -- one of the two is strictly close
        have hstrict : |((a - b : ℚ) : ℝ)| < 2 * E := by
          have hex : ∃ i, i ∈ A.leaves := by
            have : ∀ U : Tree s, ∃ i, i ∈ U.leaves := fun U => by
              induction U with
              | leaf i => exact ⟨i, by rw [Tree.leaves, mem_singleton]⟩
              | node C D ihC _ =>
                obtain ⟨i, hi⟩ := ihC
                exact ⟨i, by rw [Tree.leaves, mem_union]; exact Or.inl hi⟩
            exact this A
          obtain ⟨i, hi⟩ := hex
          have h5 := (hclose i (hsub (by rw [Tree.leaves, mem_union]; exact Or.inl hi))).2
          have hEs : |ξ - (a : ℝ)| < E ∨ |ξ - (a : ℝ)| ≤ E := Or.inr ha3
          have h6 : |ξ - (a : ℝ)| < E := by
            have hE0 : 0 < E := div_pos (exp_pos _) (by linarith)
            have hlt := hclose i (hsub (by rw [Tree.leaves, mem_union]; exact Or.inl hi))
            rw [ha1 i hi] at hlt h5
            set V : ℕ := ⌊exp (R * Y + c0)⌋₊ + 1 with hV
            have hRY : 0 ≤ R * Y + c0 := add_nonneg (mul_nonneg (by linarith) hY) hc00
            have hV2 : 2 ≤ V := by
              have : 1 ≤ ⌊exp (R * Y + c0)⌋₊ := Nat.le_floor (by exact_mod_cast one_le_exp hRY)
              omega
            have hVR : exp (R * Y + c0) < (V : ℝ) := by
              rw [hV, Nat.cast_add, Nat.cast_one]
              exact Nat.lt_floor_add_one _
            have h2 := close_of_no_mark (hl i) (hα i) (k := k i) hV2 (fun j hj hlt' => by
              have h3 : l i ^ j ≤ ⌊exp (R * Y + c0)⌋₊ := by omega
              have h4' : (l i : ℝ) ^ j ≤ exp (R * Y + c0) := by
                have h7 : ((l i ^ j : ℕ) : ℝ) ≤ (⌊exp (R * Y + c0)⌋₊ : ℝ) := by exact_mod_cast h3
                rw [Nat.cast_pow] at h7
                exact le_trans h7 (Nat.floor_le (exp_pos _).le)
              have h8 : (j : ℝ) * log (l i) ≤ R * Y + c0 := by
                have h9 := log_le_log (pow_pos (by have := hlR i; linarith) _) h4'
                rwa [log_pow, log_exp] at h9
              refine kmax i j hj ?_
              by_contra h
              exact absurd (hcon i (hsub (by rw [Tree.leaves, mem_union]; exact Or.inl hi)) j hj
                (not_le.1 h)) (not_lt.2 h8))
            rw [ha1 i hi] at h2
            have h10 : (l i : ℝ) / V < P / exp (R * Y + c0) := by
              have hVpos : (0 : ℝ) < V := lt_trans (exp_pos _) hVR
              have h11 : (l i : ℝ) / V ≤ P / V := div_le_div_of_nonneg_right (hP i) hVpos.le
              exact lt_of_le_of_lt h11 (div_lt_div_of_pos_left (by linarith) (exp_pos _) hVR)
            have h12 : P / exp (R * Y + c0) = E := by
              rw [hE, exp_add, hexpc0, exp_neg]
              have : P ≠ 0 := by linarith
              have : (Lc l : ℝ) ≠ 0 := by linarith
              field_simp
            exact lt_of_le_of_lt h2 (h12 ▸ h10)
          have h13 : |(a : ℝ) - b| ≤ |ξ - (a : ℝ)| + |ξ - (b : ℝ)| := by
            have := abs_sub_le (a : ℝ) ξ b
            rwa [abs_sub_comm (a : ℝ) ξ] at this
          rw [Rat.cast_sub]
          linarith
        have h14 : |((a - b : ℚ) : ℝ)| * ((Lc l * Nat.lcm ga gb : ℕ) : ℝ) < 1 := by
          have hprodpos : (0 : ℝ) < ((Lc l * Nat.lcm ga gb : ℕ) : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero (mul_ne_zero (Lc_ne_zero l hl) hm0)
          refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hstrict hprodpos) ?_
          rw [Nat.cast_mul]
          have h15 : 2 * E * ((Lc l : ℝ) * (Nat.lcm ga gb : ℝ))
              = exp (-(R * Y)) * (Nat.lcm ga gb : ℝ) := by
            rw [hE]
            have : (Lc l : ℝ) ≠ 0 := by linarith
            field_simp
          rw [h15]
          refine le_trans (mul_le_mul_of_nonneg_left hm (exp_pos _).le) ?_
          rw [← exp_add, neg_add_cancel, exp_zero]
        exact absurd h1 (not_le.2 h14)
      subst hab
      refine ⟨a, fun i hi => ?_, InLat.gcd ha2 hb2, ha3⟩
      rw [Tree.leaves, mem_union] at hi
      rcases hi with h | h
      · exact ha1 i h
      · exact hb1 i h
  obtain ⟨β, -, hlat, hβ⟩ := hmerge (Tree.node A0 B0) hR subset_rfl
  rw [gcdOf_pow k (Tree.node A0 B0) hG, mul_one] at hlat
  obtain ⟨z, hz⟩ := hlat
  have hLne : (Lc l : ℝ) ≠ 0 := by linarith
  have hβz : (β : ℝ) = (z : ℝ) / (Lc l : ℝ) := by
    rw [eq_div_iff hLne]
    exact_mod_cast hz
  have h1 := hdist z
  rw [← hβz] at h1
  have h2 : E < exp (-Y) := by
    have h3 : E ≤ exp (-(R * Y)) / 2 :=
      div_le_div_of_nonneg_left (exp_pos _).le two_pos (by linarith)
    have h4' : exp (-(R * Y)) ≤ exp (-Y) := by
      refine exp_le_exp.2 (neg_le_neg ?_)
      exact le_mul_of_one_le_left hY hR1
    have h5 := exp_pos (-Y)
    linarith
  linarith

/-- The effective ratio, in terms of digit changes and of non-zero digits. -/
theorem merge_window_digits (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (T : Tree s) (hG : T.gcdOf l = 1)
    (R : ℝ) (hR : T.CostLe l R) (P : ℝ) (hP : ∀ i, (l i : ℝ) ≤ P) (ξ : ℝ) (Y : ℝ) (hY : 0 ≤ Y)
    (hdist : ∀ z : ℤ, exp (-Y) ≤ |ξ - z / (Lc l : ℝ)|) :
    (∃ i ∈ T.leaves, ∃ j, 1 ≤ j ∧ digit (l i) ξ j ≠ digit (l i) ξ (j + 1) ∧
        Y < (j : ℝ) * log (l i) ∧ (j : ℝ) * log (l i) ≤ R * Y + log (2 * P * (Lc l : ℝ))) ∧
    (∃ i ∈ T.leaves, ∃ j, 1 ≤ j ∧ digit (l i) ξ j ≠ 0 ∧
        Y < (j : ℝ) * log (l i) ∧ (j : ℝ) * log (l i) ≤ R * Y + log (2 * P * (Lc l : ℝ))) := by
  constructor
  · obtain ⟨i, hi, j, hm, h1, h2⟩ := merge_window l hl T hG R hR P hP ξ
      (fun t => alphaDC (l t) ξ) (fun t => approxDC (hl t) ξ) Y hY hdist
    have hmem : j ∈ marks (alphaDC (l i) ξ) j := mem_filter.2 ⟨mem_Icc.2 ⟨hm.1, le_rfl⟩, hm.2⟩
    have hden : (((l i : ℚ) - 1) * (l i : ℚ) ^ j) ≠ 0 := by
      have a : (2 : ℚ) ≤ l i := by exact_mod_cast hl i
      have b : (0 : ℚ) < (l i : ℚ) - 1 := by linarith
      have c : (0 : ℚ) < l i := by linarith
      exact (mul_pos b (pow_pos c j)).ne'
    refine ⟨i, hi, j, hm.1, fun heq => hm.2 ?_, h1, h2⟩
    have h := alphaDC_sub (hl i) ξ hm.1
    rw [← sub_eq_zero, h, heq, sub_self, Int.cast_zero, zero_div]
  · obtain ⟨i, hi, j, hm, h1, h2⟩ := merge_window l hl T hG R hR P hP ξ
      (fun t => alphaNZ (l t) ξ) (fun t => approxNZ (hl t) ξ) Y hY hdist
    refine ⟨i, hi, j, hm.1, fun heq => hm.2 ?_, h1, h2⟩
    have h := alphaNZ_sub (hl i) ξ hm.1
    rw [← sub_eq_zero, h, heq, Int.cast_zero, zero_div]

/-! ## The lower bound for the number of marks -/

/-- A root larger than `1` of `x ^ s = x ^ (s - 1) + 1`. -/
lemma root_exists {s : ℕ} (hs : 2 ≤ s) : ∃ x : ℝ, 1 < x ∧ x ^ s = x ^ (s - 1) + 1 := by
  have hf : ContinuousOn (fun x : ℝ => x ^ s - x ^ (s - 1) - 1) (Set.Icc 1 2) := by fun_prop
  have h2 : (2 : ℝ) ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h3 : (2 : ℝ) ^ 1 ≤ 2 ^ (s - 1) := pow_le_pow_right₀ one_le_two (by omega)
  rw [pow_one] at h3
  have hmem : (0 : ℝ) ∈ Set.Icc ((1 : ℝ) ^ s - 1 ^ (s - 1) - 1) ((2 : ℝ) ^ s - 2 ^ (s - 1) - 1) := by
    refine ⟨by simp, ?_⟩
    rw [h2]
    linarith
  obtain ⟨x, hx, h0⟩ := intermediate_value_Icc one_le_two hf hmem
  refine ⟨x, lt_of_le_of_ne hx.1 fun h => ?_, by dsimp only at h0; linarith⟩
  rw [← h] at h0
  norm_num at h0

set_option maxHeartbeats 2000000 in
-- the enumeration of the marks of all the bases
/-- **No common prime: a lower bound of order `log n`.** -/
theorem count_lower {s : ℕ} (hs : 2 ≤ s) (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t)
    (hco : ∀ r : ℕ, r.Prime → ∃ t, ¬ r ∣ l t) (κ : ℝ) (h1 : 1 < κ) (hroot : κ ^ s = κ ^ (s - 1) + 1) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ ξ : ℝ, Irrational ξ → (∀ z : ℤ, δ ≤ |ξ - z / (Lc l : ℝ)|) →
      ∀ α : Fin s → ℕ → ℚ, (∀ t, Approx (l t) ξ (α t)) → ∀ n : ℕ, 1 ≤ n →
      log n / log κ - C ≤ ((∑ t, (marks (α t) n).card : ℕ) : ℝ) := by
  intro δ hδ
  have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  set P : ℝ := ∑ t, (l t : ℝ) with hP
  set c0 : ℝ := log (2 * P * (Lc l : ℝ)) with hc0
  have hlR : ∀ t, (2 : ℝ) ≤ l t := fun t => by exact_mod_cast hl t
  have hlP : ∀ t, (l t : ℝ) ≤ P := fun t => by
    rw [hP]
    exact single_le_sum (f := fun t => (l t : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ t)
  have hP2 : 2 ≤ P := le_trans (hlR ⟨0, by omega⟩) (hlP _)
  have hL1 : (1 : ℝ) ≤ Lc l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Lc_ne_zero l hl)
  have hLne : (Lc l : ℝ) ≠ 0 := by linarith
  have h4 : 4 ≤ 2 * P * (Lc l : ℝ) := by
    have h := le_mul_of_one_le_right (show 0 ≤ 2 * P by linarith) hL1
    linarith
  have hexpc0 : exp c0 = 2 * P * (Lc l : ℝ) := by rw [hc0, exp_log (by linarith)]
  have hc00 : 0 ≤ c0 := log_nonneg (by linarith)
  set T : ℝ := max 1 (log (P / δ) + 1) with hT
  have hT1 : 1 ≤ T := le_max_left _ _
  have hTP : log (P / δ) + 1 ≤ T := le_max_right _ _
  set W : ℝ := 2 ^ s * (2 * T + 2 * c0) with hW
  have hW0 : 0 < W := by rw [hW]; exact mul_pos (by positivity) (by linarith)
  refine ⟨-(log (log 2) / log κ) + log W / log κ + (((0 : ℕ) : ℝ) + 1),
    fun ξ hξ hdist α hα n hn => ?_⟩
  -- the marks of all the bases, listed by the keys `s * l t ^ k + t`
  set S : ℕ → Prop := fun x => x = 0 ∨ ∃ (t : Fin s) (k : ℕ), IsMark (α t) k ∧ x = s * l t ^ k + t.val with hS
  have hspos : 0 < s := by omega
  have hkey : ∀ (t : Fin s) (m : ℕ), (s * m + t.val) / s = m := fun t m => by
    rw [Nat.mul_add_div hspos, Nat.div_eq_of_lt t.isLt, add_zero]
  have hSinf : (Set.ofPred S).Infinite := by
    refine Set.infinite_of_forall_exists_gt fun a => ?_
    set t0 : Fin s := ⟨0, by omega⟩
    obtain ⟨k, hk, hm⟩ := exists_mark_gt (hl t0) hξ (hα t0) a
    refine ⟨s * l t0 ^ k + t0.val, Or.inr ⟨t0, k, hm, rfl⟩, lt_of_lt_of_le hk ?_⟩
    have h2 : k < l t0 ^ k := Nat.lt_pow_self (by have := hl t0; omega)
    have h3 : l t0 ^ k ≤ s * l t0 ^ k := Nat.le_mul_of_pos_left _ hspos
    omega
  set v : ℕ → ℕ := Nat.nth S with hv
  have hvmono : StrictMono v := Nat.nth_strictMono hSinf
  have hvS : ∀ i, S (v i) := fun i => Nat.nth_mem_of_infinite hSinf i
  have hv0 : v 0 = 0 := by
    rw [hv, Nat.nth_zero]
    exact Nat.le_zero.1 (Nat.sInf_le (show (0 : ℕ) ∈ Set.ofPred S from Or.inl rfl))
  have hidx : ∀ x, S x → ∃ j, v j = x := by
    intro x hx
    classical
    exact ⟨Nat.count S x, Nat.nth_count hx⟩
  have hnext : ∀ i x, S x → v i < x → v (i + 1) ≤ x := by
    intro i x hx hlt
    obtain ⟨j, rfl⟩ := hidx x hx
    exact hvmono.monotone (hvmono.lt_iff_lt.1 hlt)
  have hdata : ∀ i, 1 ≤ i → ∃ t : Fin s, ∃ k, IsMark (α t) k ∧ v i = s * l t ^ k + t.val := by
    intro i hi
    rcases hvS i with h | h
    · have := hvmono (show 0 < i by omega)
      omega
    · exact h
  set h : ℕ → ℕ := fun i => v i / s with hh
  have hhmono : Monotone h := fun i j hij => Nat.div_le_div_right (hvmono.monotone hij)
  have hh0 : h 0 = 0 := by simp [hh, hv0]
  have hh2 : ∀ i, 1 ≤ i → 2 ≤ h i := by
    intro i hi
    obtain ⟨t, k, hm, hvk⟩ := hdata i hi
    have e : h i = l t ^ k := by simp only [hh]; rw [hvk, hkey]
    rw [e]
    exact le_trans (hl t) (Nat.le_self_pow (by have := hm.1; omega) _)
  have hunbh : ∀ a : ℕ, ∃ i, a ≤ h i := by
    intro a
    refine ⟨s * a, ?_⟩
    simp only [hh]
    rw [Nat.le_div_iff_mul_le hspos, mul_comm]
    exact hvmono.id_le _
  set z : ℕ → ℝ := fun i => log (h i) with hz
  have hz0 : z 0 = 0 := by simp [hz, hh0]
  have hznn : ∀ i, 0 ≤ z i := fun i => log_natCast_nonneg _
  have hzmono : Monotone z := by
    intro i j hij
    rcases Nat.eq_zero_or_pos (h i) with h0 | h0
    · have : z i = 0 := by simp [hz, h0]
      rw [this]; exact hznn j
    · exact log_le_log (by exact_mod_cast h0) (by exact_mod_cast hhmono hij)
  -- no mark strictly between two consecutive heights
  have nomark : ∀ i (t : Fin s) (j : ℕ), IsMark (α t) j → l t ^ j < h (i + 1) → l t ^ j ≤ h i := by
    intro i t j hj hlt
    by_contra hcon
    rw [not_le] at hcon
    have hx : S (s * l t ^ j + t.val) := Or.inr ⟨t, j, hj, rfl⟩
    have h2 : v i < s * l t ^ j + t.val := by
      by_contra h3
      have h4' := Nat.div_le_div_right (c := s) (not_lt.1 h3)
      rw [hkey] at h4'
      exact absurd (lt_of_lt_of_le hcon h4') (lt_irrefl _)
    have h5 := Nat.div_le_div_right (c := s) (hnext i _ hx h2)
    rw [hkey] at h5
    exact absurd (lt_of_lt_of_le hlt h5) (lt_irrefl _)
  have h1big : (h 1 : ℝ) ≤ P / δ := by
    have hh1 := hh2 1 le_rfl
    set t0 : Fin s := ⟨0, by omega⟩
    have hc := close_of_no_mark (hl t0) (hα t0) (k := 0) hh1 (fun j hj hlt => by
      have := nomark 0 t0 j hj hlt
      rw [hh0] at this
      have hp := pow_pos (show 0 < l t0 by have := hl t0; omega) j
      omega)
    obtain ⟨w, hw⟩ := inLat_approx l hl t0 (hα t0) 0
    rw [pow_zero, mul_one] at hw
    have hα0 : (α t0 0 : ℝ) = (w : ℝ) / (Lc l : ℝ) := by
      rw [eq_div_iff hLne]; exact_mod_cast hw
    have hd := hdist w
    rw [← hα0] at hd
    have hpos : (0 : ℝ) < h 1 := by exact_mod_cast (show 0 < h 1 by omega)
    have h5 := le_trans hd (le_trans hc (div_le_div_of_nonneg_right (hlP t0) hpos.le))
    rw [le_div_iff₀ hpos] at h5
    rw [le_div_iff₀ hδ, mul_comm]
    exact h5
  -- the recursion
  have hrec : ∀ i, 1 ≤ i → P / δ < h (i + 1) → z (i + 1) ≤ z i + z (i + 1 - s) + c0 := by
    intro i hi hbig
    rcases (hhmono (Nat.le_succ i)).eq_or_lt with heq | hlt
    · have e : z (i + 1) = z i := by simp only [hz]; rw [← heq]
      rw [e]
      have := hznn (i + 1 - s)
      linarith
    have hhi := hh2 i hi
    have hhi1 := hh2 (i + 1) (by omega)
    have hpos : (0 : ℝ) < h (i + 1) := by exact_mod_cast (show 0 < h (i + 1) by omega)
    classical
    set kp : Fin s → ℕ := fun t => Nat.findGreatest
      (fun j => (j = 0 ∨ IsMark (α t) j) ∧ l t ^ j ≤ h i) (h i) with hkp
    have kp_spec : ∀ t, (kp t = 0 ∨ IsMark (α t) (kp t)) ∧ l t ^ kp t ≤ h i := by
      intro t
      have h0 : (0 = 0 ∨ IsMark (α t) 0) ∧ l t ^ 0 ≤ h i :=
        ⟨Or.inl rfl, by rw [pow_zero]; omega⟩
      exact Nat.findGreatest_spec (P := fun j => (j = 0 ∨ IsMark (α t) j) ∧ l t ^ j ≤ h i)
        (Nat.zero_le (h i)) h0
    have hclose : ∀ t, |ξ - (α t (kp t) : ℝ)| ≤ P / h (i + 1) := by
      intro t
      refine le_trans (close_of_no_mark (hl t) (hα t) hhi1 (fun j hj hjlt => ?_))
        (div_le_div_of_nonneg_right (hlP t) hpos.le)
      have h2 := nomark i t j hj hjlt
      refine Nat.le_findGreatest ?_ ⟨Or.inr hj, h2⟩
      have : j < l t ^ j := Nat.lt_pow_self (by have := hl t; omega)
      omega
    obtain ⟨u, -, hu⟩ := exists_min_image univ (fun t => l t ^ kp t) univ_nonempty
    have hlpos : ∀ t j, 0 < l t ^ j := fun t j => pow_pos (by have := hl t; omega) j
    -- the oldest last mark
    have hold : log ((l u ^ kp u : ℕ) : ℝ) ≤ z (i + 1 - s) := by
      rcases Nat.eq_zero_or_pos (kp u) with h0 | h0
      · rw [h0, pow_zero, Nat.cast_one, log_one]; exact hznn _
      have hall : ∀ t, IsMark (α t) (kp t) := by
        intro t
        rcases (kp_spec t).1 with h2 | h2
        · have h3 := hu t (mem_univ t)
          rw [h2, pow_zero] at h3
          have h4' : 2 ≤ l u ^ kp u := le_trans (hl u) (Nat.le_self_pow (by omega) _)
          omega
        · exact h2
      set x : Fin s → ℕ := fun t => s * l t ^ kp t + t.val with hx
      have hxS : ∀ t, S (x t) := fun t => Or.inr ⟨t, kp t, hall t, rfl⟩
      choose J hJ using fun t => hidx (x t) (hxS t)
      have hxdiv : ∀ t, h (J t) = l t ^ kp t := fun t => by
        simp only [hh]; rw [hJ t]; exact hkey t _
      have hJle : ∀ t, J t ≤ i := by
        intro t
        by_contra h2
        have h3 := hhmono (show i + 1 ≤ J t by omega)
        rw [hxdiv t] at h3
        exact absurd (lt_of_lt_of_le hlt (le_trans h3 (kp_spec t).2)) (lt_irrefl _)
      have hJinj : Function.Injective J := by
        intro a b hab
        have h2 : x a = x b := by rw [← hJ a, ← hJ b, hab]
        have h3 := congrArg (fun y => y % s) h2
        simp only [hx, Nat.mul_add_mod] at h3
        rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h3
        exact Fin.ext h3
      obtain ⟨t1, -, ht1⟩ := exists_min_image univ J univ_nonempty
      have hcard : s ≤ i + 1 - J t1 := by
        have h2 : (univ.image J) ⊆ Icc (J t1) i := by
          intro y hy
          obtain ⟨t, -, rfl⟩ := mem_image.1 hy
          exact mem_Icc.2 ⟨ht1 t (mem_univ t), hJle t⟩
        have h3 := card_le_card h2
        rwa [card_image_of_injective _ hJinj, card_univ, Fintype.card_fin, Nat.card_Icc] at h3
      have h4' : l u ^ kp u ≤ h (i + 1 - s) := by
        refine le_trans (hu t1 (mem_univ t1)) ?_
        rw [← hxdiv t1]
        exact hhmono (by omega)
      exact log_le_log (by exact_mod_cast hlpos u (kp u)) (by exact_mod_cast h4')
    -- the approximants are not all equal
    have hne : ∃ w, α w (kp w) ≠ α u (kp u) := by
      by_contra hall
      push Not at hall
      have hlat : ∀ t ∈ (univ : Finset (Fin s)), InLat (Lc l * l t ^ kp t) (α u (kp u)) := by
        intro t _
        rw [← hall t]
        exact inLat_approx l hl t (hα t) (kp t)
      have h2 := InLat.finset_gcd univ (fun t => l t ^ kp t) univ_nonempty hlat
      have h3 : univ.gcd (fun t => l t ^ kp t) = 1 := by
        by_contra h4'
        obtain ⟨r, hr, hdvd⟩ := Nat.exists_prime_and_dvd h4'
        obtain ⟨t, ht⟩ := hco r hr
        exact ht (hr.dvd_of_dvd_pow (hdvd.trans (Finset.gcd_dvd (mem_univ t))))
      rw [h3, mul_one] at h2
      obtain ⟨w, hw⟩ := h2
      have hval : (α u (kp u) : ℝ) = (w : ℝ) / (Lc l : ℝ) := by
        rw [eq_div_iff hLne]; exact_mod_cast hw
      have hd := hdist w
      rw [← hval] at hd
      have h5 := le_trans hd (hclose u)
      rw [le_div_iff₀ hpos] at h5
      rw [div_lt_iff₀ hδ] at hbig
      linarith
    obtain ⟨w, hw⟩ := hne
    have hlat : InLat (Lc l * (l w ^ kp w * l u ^ kp u)) (α w (kp w) - α u (kp u)) :=
      InLat.sub ((inLat_approx l hl w (hα w) (kp w)).mono (mul_dvd_mul_left _ (dvd_mul_right _ _)))
        ((inLat_approx l hl u (hα u) (kp u)).mono (mul_dvd_mul_left _ (dvd_mul_left _ _)))
    have h2 := hlat.one_le (sub_ne_zero.2 hw)
      (mul_ne_zero (Lc_ne_zero l hl) (mul_ne_zero (hlpos _ _).ne' (hlpos _ _).ne'))
    have h3 : |((α w (kp w) - α u (kp u) : ℚ) : ℝ)| ≤ 2 * P / h (i + 1) := by
      rw [Rat.cast_sub]
      have h4' := abs_sub_le (α w (kp w) : ℝ) ξ (α u (kp u))
      rw [abs_sub_comm (α w (kp w) : ℝ) ξ] at h4'
      have h5 := hclose w
      have h6 := hclose u
      have e : 2 * P / (h (i + 1) : ℝ) = P / h (i + 1) + P / h (i + 1) := by ring
      rw [e]
      linarith
    set a : ℝ := ((l w ^ kp w : ℕ) : ℝ) with ha
    set b : ℝ := ((l u ^ kp u : ℕ) : ℝ) with hb
    have hapos : 0 < a := by rw [ha]; exact_mod_cast hlpos w (kp w)
    have hbpos : 0 < b := by rw [hb]; exact_mod_cast hlpos u (kp u)
    have h7 : (h (i + 1) : ℝ) ≤ exp c0 * (a * b) := by
      have h8 : 1 ≤ 2 * P / h (i + 1) * ((Lc l : ℝ) * (a * b)) := by
        refine le_trans h2 ?_
        rw [Nat.cast_mul, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right h3 (by positivity)
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos, one_mul] at h8
      rw [hexpc0]
      linarith [h8]
    have h9 := log_le_log hpos h7
    rw [log_mul (exp_pos _).ne' (mul_pos hapos hbpos).ne', log_mul hapos.ne' hbpos.ne', log_exp] at h9
    have h10 : log a ≤ z i := by
      refine log_le_log hapos ?_
      rw [ha]
      exact_mod_cast (kp_spec w).2
    change z (i + 1) ≤ _
    change z (i + 1) ≤ c0 + (log a + log b) at h9
    linarith
  -- the first index above the threshold
  have hPδ : 0 < P / δ := div_pos (by linarith) hδ
  have hunb : ∃ i, T ≤ z i := by
    obtain ⟨a, ha⟩ := exists_nat_gt (exp T)
    obtain ⟨i, hi⟩ := hunbh a
    refine ⟨i, ?_⟩
    have h2 : exp T ≤ (h i : ℝ) := le_trans ha.le (by exact_mod_cast hi)
    have h3 := log_le_log (exp_pos T) h2
    rwa [log_exp] at h3
  have hbig_of : ∀ i, T ≤ z i → P / δ < h i := by
    intro i hi
    have hi0 : 0 < h i := by
      rcases Nat.eq_zero_or_pos (h i) with h0 | h0
      · have : z i = 0 := by simp [hz, h0]
        linarith
      · exact h0
    refine (log_lt_log_iff hPδ (by exact_mod_cast hi0)).1 ?_
    change log (P / δ) < z i
    linarith
  classical
  set J := Nat.find hunb with hJdef
  have hJspec : T ≤ z J := Nat.find_spec hunb
  have hJmin : ∀ i, i < J → z i < T := fun i hi => not_le.1 (Nat.find_min hunb hi)
  have hz1 : z 1 < T := by
    have hpos : (0 : ℝ) < h 1 := by exact_mod_cast (show 0 < h 1 by have := hh2 1 le_rfl; omega)
    have h2 := log_le_log hpos h1big
    change z 1 ≤ _ at h2
    linarith
  have hJ2 : 2 ≤ J := by
    by_contra hcon
    have : J = 0 ∨ J = 1 := by omega
    rcases this with e | e
    · rw [e, hz0] at hJspec; linarith
    · rw [e] at hJspec; linarith
  have hJle : z J ≤ 2 * T + c0 := by
    have e1 : J - 1 + 1 = J := by omega
    have h2 := hrec (J - 1) (by omega) (by rw [e1]; exact hbig_of J hJspec)
    rw [e1] at h2
    have a0 : z (J - 1) < T := hJmin (J - 1) (by omega)
    have a1 : z (J - s) ≤ z (J - 1) := hzmono (by omega)
    linarith
  have hrecw : ∀ m, J ≤ m → z (m + 1) + c0 ≤ (z m + c0) + (z (m + 1 - s) + c0) := by
    intro m hm
    have h2 := hrec m (by omega) (hbig_of (m + 1) (le_trans hJspec (hzmono (by omega))))
    linarith
  have hdouble : ∀ j, z (J + j) + c0 ≤ 2 ^ j * (z J + c0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h2 := hrecw (J + j) (by omega)
      have h3 : z (J + j + 1 - s) ≤ z (J + j) := hzmono (by omega)
      have e : J + (j + 1) = J + j + 1 := by omega
      rw [e, pow_succ]
      linarith
  have hbase : ∀ i, i ≤ J + s → z i + c0 ≤ W := by
    intro i hi
    have h2 : z i ≤ z (J + s) := hzmono hi
    have h3 := hdouble s
    have h4' : z J + c0 ≤ 2 * T + 2 * c0 := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4' (show (0 : ℝ) ≤ 2 ^ s by positivity)
    rw [hW]
    linarith
  have hgrow : ∀ i, z i + c0 ≤ W * κ ^ i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      by_cases hi : i ≤ J + s
      · exact le_trans (hbase i hi) (le_mul_of_one_le_right hW0.le (one_le_pow₀ h1.le))
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have h2 := hrecw m (by omega)
      have h3 := ih m (by omega)
      have h4' := ih (m + 1 - s) (by omega)
      have e : κ ^ m + κ ^ (m + 1 - s) = κ ^ (m + 1) := by
        obtain ⟨d, hd⟩ : ∃ d, d = m + 1 - s := ⟨_, rfl⟩
        have e1 : m = d + (s - 1) := by omega
        have e2 : m + 1 = d + s := by omega
        rw [← hd, e2, e1, pow_add, pow_add, hroot]
        ring
      rw [← e, mul_add]
      linarith
  -- counting
  set V : ℕ := 2 ^ n with hV
  have hexM : ∃ M, V < h (M + 1) := by
    obtain ⟨i, hi⟩ := hunbh (V + 2)
    refine ⟨i, lt_of_lt_of_le (by omega) (le_trans hi (hhmono (Nat.le_succ i)))⟩
  set M := Nat.find hexM with hMdef
  have hMspec : V < h (M + 1) := Nat.find_spec hexM
  have hMle : ∀ i, 1 ≤ i → i ≤ M → h i ≤ V := by
    intro i hi hiM
    have h2 := Nat.find_min hexM (show i - 1 < M by omega)
    have e : i - 1 + 1 = i := by omega
    rw [e] at h2
    omega
  have hcount : M ≤ ∑ t, (marks (α t) n).card := by
    choose! bt kk hmk hvk using hdata
    have h2 : (Icc 1 M).card ≤ (univ.sigma fun t => marks (α t) n).card := by
      refine card_le_card_of_injOn (fun i => ⟨bt i, kk i⟩) (fun i hi => ?_) (fun a ha b hb hab => ?_)
      · rw [mem_coe, mem_Icc] at hi
        rw [mem_coe, mem_sigma]
        refine ⟨mem_univ _, ?_⟩
        have hm := hmk i hi.1
        have e : h i = l (bt i) ^ kk i := by simp only [hh]; rw [hvk i hi.1, hkey]
        have h3 := hMle i hi.1 hi.2
        rw [e, hV] at h3
        have h4' : 2 ^ kk i ≤ 2 ^ n := le_trans (Nat.pow_le_pow_left (hl _) _) h3
        have h5 := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 h4'
        exact mem_filter.2 ⟨mem_Icc.2 ⟨hm.1, h5⟩, hm.2⟩
      · rw [mem_coe, mem_Icc] at ha hb
        have e1 : bt a = bt b := congrArg Sigma.fst hab
        have e2 : kk a = kk b := by
          have := congrArg (fun p : Σ _ : Fin s, ℕ => p.2) hab
          exact this
        apply hvmono.injective
        rw [hvk a ha.1, hvk b hb.1, e1, e2]
    rw [Nat.card_Icc, card_sigma] at h2
    omega
  have hzV : (n : ℝ) * log 2 < z (M + 1) := by
    have a : (V : ℝ) < h (M + 1) := by exact_mod_cast hMspec
    have b := log_lt_log (by exact_mod_cast (show 0 < V by rw [hV]; positivity)) a
    rw [hV, Nat.cast_pow, log_pow] at b
    exact b
  have hfin : (n : ℝ) * log 2 < κ ^ (M + 1 + 0) * W := by
    refine lt_of_lt_of_le hzV ?_
    have := hgrow (M + 1)
    rw [add_zero, mul_comm]
    linarith
  have h2 := TwoPrimesSeveralGolden.count_bound (K := 0) (M := M) h1 hW0 hn hfin
  exact le_trans h2 (by exact_mod_cast hcount)

/-- **No common prime**, for digit changes and for non-zero digits. -/
theorem count_lower_digits {s : ℕ} (hs : 2 ≤ s) (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t)
    (hco : ∀ r : ℕ, r.Prime → ∃ t, ¬ r ∣ l t) (κ : ℝ) (h1 : 1 < κ) (hroot : κ ^ s = κ ^ (s - 1) + 1) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ ξ : ℝ, Irrational ξ → (∀ z : ℤ, δ ≤ |ξ - z / (Lc l : ℝ)|) →
      ∀ n : ℕ, 1 ≤ n →
      log n / log κ - C ≤ ((∑ t, DC (l t) ξ n : ℕ) : ℝ) ∧
      log n / log κ - C ≤ ((∑ t, NZ (l t) ξ n : ℕ) : ℝ) := by
  intro δ hδ
  obtain ⟨C, hC⟩ := count_lower hs l hl hco κ h1 hroot δ hδ
  refine ⟨C, fun ξ hξ hdist n hn => ⟨?_, ?_⟩⟩
  · have := hC ξ hξ hdist (fun t => alphaDC (l t) ξ) (fun t => approxDC (hl t) ξ) n hn
    simp only [card_marks_DC (hl _)] at this
    exact this
  · have := hC ξ hξ hdist (fun t => alphaNZ (l t) ξ) (fun t => approxNZ (hl t) ξ) n hn
    simp only [card_marks_NZ (hl _)] at this
    exact this

/-! ## A common prime: no bound for all large `n` -/

/-- Just to the right of `m / r ^ k` the digits after the place `k` vanish. -/
lemma digit_zero_of_near {l r k n : ℕ} (hr : r ∣ l) (hr0 : r ≠ 0) (hl : l ≠ 0) (m : ℤ) {ξ : ℝ}
    (hlo : (m : ℝ) / (r : ℝ) ^ k ≤ ξ) (hhi : (ξ - (m : ℝ) / (r : ℝ) ^ k) * (l : ℝ) ^ (n + 1) < 1)
    {j : ℕ} (hj : k < j) (hjn : j ≤ n + 1) : digit l ξ j = 0 := by
  obtain ⟨c, hc⟩ := hr
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr0
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hl
  have key : ∀ i, k ≤ i → i ≤ n + 1 → ⌊ξ * (l : ℝ) ^ i⌋ = m * (c : ℤ) ^ k * (l : ℤ) ^ (i - k) := by
    intro i hki hin
    have e : (m : ℝ) / (r : ℝ) ^ k * (l : ℝ) ^ i
        = ((m * (c : ℤ) ^ k * (l : ℤ) ^ (i - k) : ℤ) : ℝ) := by
      have e1 : (l : ℝ) ^ i = (l : ℝ) ^ k * (l : ℝ) ^ (i - k) := by
        rw [← pow_add]; congr 1; omega
      have e2 : (l : ℝ) ^ k = (r : ℝ) ^ k * (c : ℝ) ^ k := by
        rw [← mul_pow]; congr 1; exact_mod_cast hc
      push_cast
      rw [e1, e2]
      field_simp
    rw [Int.floor_eq_iff, ← e]
    refine ⟨mul_le_mul_of_nonneg_right hlo (by positivity), ?_⟩
    have h1 : (ξ - (m : ℝ) / (r : ℝ) ^ k) * (l : ℝ) ^ i < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlR hin) (by linarith)) hhi
    rw [sub_mul] at h1
    linarith
  unfold digit
  rw [key j (by omega) hjn, key (j - 1) (by omega) (by omega)]
  have e : j - k = j - 1 - k + 1 := by omega
  rw [e, pow_succ]
  ring

/-- **A common prime.**  Outside a set of the first category both sums are at most `f n` for arbitrarily
large `n`. -/
theorem residual_of_common_prime {s : ℕ} (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (r : ℕ) (hr : r.Prime)
    (hdvd : ∀ t, r ∣ l t) (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    {ξ : ℝ | ∀ N : ℕ, ∃ n, N ≤ n ∧ ((∑ t, DC (l t) ξ n : ℕ) : ℝ) ≤ f n ∧
      ((∑ t, NZ (l t) ξ n : ℕ) : ℝ) ≤ f n} ∈ residual ℝ := by
  set P : ℕ := (∑ t, l t) + 1 with hP
  have hlP : ∀ t, l t ≤ P := fun t => by
    have := single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_univ t)
    omega
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
  set U : ℕ → Set ℝ := fun N => ⋃ (m : ℤ) (k : ℕ) (n : ℕ) (_ : max N k ≤ n)
    (_ : ((s * k : ℕ) : ℝ) ≤ f n),
    Set.Ioo ((m : ℝ) / (r : ℝ) ^ k) ((m : ℝ) / (r : ℝ) ^ k + ((P : ℝ) ^ (n + 1))⁻¹) with hU
  have hopen : ∀ N, IsOpen (U N) := fun N => by
    exact isOpen_iUnion fun m => isOpen_iUnion fun k => isOpen_iUnion fun n =>
      isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo
  have hdense : ∀ N, Dense (U N) := by
    intro N
    refine dense_of_exists_between fun a b hab => ?_
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (b - a))
      (show (1 : ℝ) < r by exact_mod_cast hr.one_lt)
    have hrk : (0 : ℝ) < (r : ℝ) ^ k := pow_pos hr0 _
    have hstep : 1 / (r : ℝ) ^ k < b - a := by
      rw [one_div_lt hrk (sub_pos.2 hab)]
      exact hk
    set m : ℤ := ⌊a * (r : ℝ) ^ k⌋ + 1 with hm
    set x : ℝ := (m : ℝ) / (r : ℝ) ^ k with hx
    have hax : a < x := by
      rw [hx, lt_div_iff₀ hrk, hm]
      push_cast
      exact Int.lt_floor_add_one _
    have hxb : x < b := by
      have h1 : x ≤ a + 1 / (r : ℝ) ^ k := by
        rw [hx, div_le_iff₀ hrk, add_mul, one_div, inv_mul_cancel₀ hrk.ne', hm]
        push_cast
        have := Int.floor_le (a * (r : ℝ) ^ k)
        linarith
      linarith
    obtain ⟨n, hn1, hn2⟩ : ∃ n, max N k ≤ n ∧ ((s * k : ℕ) : ℝ) ≤ f n := by
      have h1 := (eventually_ge_atTop (max N k)).and (hf.eventually_ge_atTop ((s * k : ℕ) : ℝ))
      exact h1.exists
    set w : ℝ := min ((P : ℝ) ^ (n + 1))⁻¹ (b - x) with hw
    have hw0 : 0 < w := lt_min (inv_pos.2 (pow_pos hP0 _)) (sub_pos.2 hxb)
    have hw1 : w ≤ ((P : ℝ) ^ (n + 1))⁻¹ := min_le_left _ _
    have hw2 : w ≤ b - x := min_le_right _ _
    refine ⟨x + w / 2, ?_, by linarith, by linarith⟩
    refine Set.mem_iUnion.2 ⟨m, Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨n,
      Set.mem_iUnion.2 ⟨hn1, Set.mem_iUnion.2 ⟨hn2, ?_⟩⟩⟩⟩⟩
    exact ⟨by rw [← hx]; linarith, by rw [← hx]; linarith⟩
  have hres : (⋂ N, U N) ∈ residual ℝ :=
    countable_iInter_mem.2 fun N => residual_of_dense_open (hopen N) (hdense N)
  refine mem_of_superset hres fun ξ hξ N => ?_
  have h := Set.mem_iInter.1 hξ N
  simp only [hU, Set.mem_iUnion] at h
  obtain ⟨m, k, n, hn1, hn2, hlo, hhi⟩ := h
  have hkn : k ≤ n := le_trans (le_max_right _ _) hn1
  have hzero : ∀ t j, k < j → j ≤ n + 1 → digit (l t) ξ j = 0 := by
    intro t j hj hjn
    refine digit_zero_of_near (hdvd t) hr.ne_zero (by have := hl t; omega) m hlo.le ?_ hj hjn
    have hPn : (0 : ℝ) < (P : ℝ) ^ (n + 1) := pow_pos hP0 _
    have h1 : ξ - (m : ℝ) / (r : ℝ) ^ k < ((P : ℝ) ^ (n + 1))⁻¹ := by linarith
    have h2 : (l t : ℝ) ^ (n + 1) ≤ (P : ℝ) ^ (n + 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hlP t) _
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 (by linarith)) ?_
    have h3 := mul_lt_mul_of_pos_right h1 hPn
    rwa [inv_mul_cancel₀ hPn.ne'] at h3
  have hsum : ∀ g : Fin s → ℕ, (∀ t, g t ≤ k) → ((∑ t, g t : ℕ) : ℝ) ≤ f n := by
    intro g hg
    refine le_trans ?_ hn2
    have : ∑ t, g t ≤ s * k := by
      refine le_trans (sum_le_sum fun t _ => hg t) ?_
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    exact_mod_cast this
  refine ⟨n, le_trans (le_max_left _ _) hn1, hsum _ fun t => ?_, hsum _ fun t => ?_⟩
  · have hsub : (Icc 1 n).filter (fun j => digit (l t) ξ j ≠ digit (l t) ξ (j + 1)) ⊆ Icc 1 k := by
      intro j hj
      rw [mem_filter, mem_Icc] at hj
      refine mem_Icc.2 ⟨hj.1.1, ?_⟩
      by_contra hjk
      exact hj.2 (by rw [hzero t j (by omega) (by omega), hzero t (j + 1) (by omega) (by omega)])
    have := card_le_card hsub
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
  · have hsub : (Icc 1 n).filter (fun j => digit (l t) ξ j ≠ 0) ⊆ Icc 1 k := by
      intro j hj
      rw [mem_filter, mem_Icc] at hj
      refine mem_Icc.2 ⟨hj.1.1, ?_⟩
      by_contra hjk
      exact hj.2 (hzero t j (by omega) (by omega))
    have := card_le_card hsub
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at this

end TwoPrimesNoCommonPrime
