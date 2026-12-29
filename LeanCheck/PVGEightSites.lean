import Mathlib

/-!
# Sites with the distances 0, 1, 2, 3

This file has the combinatorial part of the bound `n + 8` in `PVGEightPlusEight`.

`N` is a finite set of balanced patterns on `n = 4 ν` sites with positive weights `D x`. The
total weight is `4 + 1 / ν`. The distance of two sites is the weight of the patterns that
separate them. All distances are `0`, `1`, `2` or `3`, the sum of the three distances between
three sites is even, and the distances from one site have the sum `8 ν + 2`.

For `ν ≥ 4` this is possible only for `ν = 5`, and then `N` has at least 21 patterns
(`Sites.main`).
-/

open Finset

namespace PVGEight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `1` if the pattern separates the two sites, `0` if not. -/
def sepBy (i j : V) (x : V → ℤ) : ℝ := if x i = x j then 0 else 1

omit [Fintype V] [DecidableEq V] in
theorem sepBy_nonneg (i j : V) (x : V → ℤ) : 0 ≤ sepBy i j x := by
  unfold sepBy; split_ifs <;> norm_num
omit [Fintype V] [DecidableEq V] in
theorem sepBy_le (i j : V) (x : V → ℤ) : sepBy i j x ≤ 1 := by
  unfold sepBy; split_ifs <;> norm_num
omit [Fintype V] [DecidableEq V] in
theorem sepBy_eq_zero {i j : V} {x : V → ℤ} : sepBy i j x = 0 ↔ x i = x j := by
  unfold sepBy; split_ifs with h <;> simp [h]
omit [Fintype V] [DecidableEq V] in
theorem sepBy_eq_one {i j : V} {x : V → ℤ} : sepBy i j x = 1 ↔ x i ≠ x j := by
  unfold sepBy; split_ifs with h <;> simp [h]
omit [Fintype V] [DecidableEq V] in
theorem sepBy_or (i j : V) (x : V → ℤ) : sepBy i j x = 0 ∨ sepBy i j x = 1 := by
  unfold sepBy; split_ifs <;> simp

/-- Weighted balanced patterns with the distances `0, 1, 2, 3`. -/
structure Sites (N : Finset (V → ℤ)) (D : (V → ℤ) → ℝ) (δ : V → V → ℕ) (ν : ℕ) : Prop where
  card : Fintype.card V = 4 * ν
  four : 4 ≤ ν
  sign : ∀ x ∈ N, ∀ i, x i = 1 ∨ x i = -1
  pos : ∀ x ∈ N, 0 < D x
  total : ∑ x ∈ N, D x = 4 + 1 / (ν : ℝ)
  dist : ∀ i j, ∑ x ∈ N, D x * sepBy i j x = δ i j
  le : ∀ i j, δ i j ≤ 3
  even : ∀ i j k, Even (δ i j + δ j k + δ i k)
  row : ∀ i, ∑ j, δ i j = 8 * ν + 2
  bal : ∀ x ∈ N, ∑ v, x v = 0

/-- Sets with whole weights, also of the intersections, do not cover a set of the weight
`2 + ε`. -/
theorem no_cover {α ι : Type*} [DecidableEq α] {X : Finset α} {D : α → ℝ}
    (pos : ∀ x ∈ X, 0 < D x) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (tot : ∑ x ∈ X, D x = 2 + ε)
    (F : ι → Finset α) (sub : ∀ k, F k ⊆ X)
    (int : ∀ k l, ∃ z : ℤ, ∑ x ∈ F k ∩ F l, D x = z) (cov : ∀ x ∈ X, ∃ k, x ∈ F k) : False := by
  have mono : ∀ {A B : Finset α}, A ⊆ B → B ⊆ X → ∑ x ∈ A, D x ≤ ∑ x ∈ B, D x := fun h1 h2 =>
    sum_le_sum_of_subset_of_nonneg h1 fun x hx _ => (pos x (h2 hx)).le
  have nn : ∀ {A : Finset α}, A ⊆ X → 0 ≤ ∑ x ∈ A, D x := fun h => sum_nonneg fun x hx =>
    (pos x (h hx)).le
  have one : ∀ k, ∃ z : ℤ, ∑ x ∈ F k, D x = z := fun k => by
    obtain ⟨z, hz⟩ := int k k; exact ⟨z, by rwa [inter_self] at hz⟩
  -- a point of `F l` outside `F k` costs at least one unit
  have str : ∀ k l y, y ∈ F l → y ∉ F k →
      ∑ x ∈ F k ∩ F l, D x + 1 ≤ ∑ x ∈ F l, D x := by
    intro k l y hy hn
    obtain ⟨z, hz⟩ := int k l
    obtain ⟨w, hw⟩ := one l
    have : ∑ x ∈ F k ∩ F l, D x < ∑ x ∈ F l, D x :=
      sum_lt_sum_of_subset inter_subset_right hy (fun h => hn (mem_inter.mp h).1)
        (pos y (sub l hy)) fun x hx _ => (pos x (sub l hx)).le
    rw [hz, hw] at this ⊢
    have : z < w := by exact_mod_cast this
    exact_mod_cast (by omega : z + 1 ≤ w)
  have un : ∀ A B : Finset α, ∑ x ∈ A ∪ B, D x + ∑ x ∈ A ∩ B, D x
      = ∑ x ∈ A, D x + ∑ x ∈ B, D x := fun A B => sum_union_inter
  by_cases big : ∃ k, (2 : ℝ) ≤ ∑ x ∈ F k, D x
  · obtain ⟨k, hk⟩ := big
    obtain ⟨z, hz⟩ := one k
    obtain ⟨y, hy, hn⟩ : ∃ y ∈ X, y ∉ F k := by
      by_contra hc; push Not at hc
      have : F k = X := Subset.antisymm (sub k) hc
      rw [this, tot] at hz
      have a : (2 : ℤ) < z := by exact_mod_cast (by linarith : (2 : ℝ) < z)
      have b : z < (3 : ℤ) := by exact_mod_cast (by linarith : (z : ℝ) < 3)
      omega
    obtain ⟨l, hl⟩ := cov y hy
    have a := str k l y hl hn
    have b := un (F k) (F l)
    have c := mono (union_subset (sub k) (sub l)) Subset.rfl
    linarith
  · push Not at big
    have small : ∀ k, ∑ x ∈ F k, D x ≤ 1 := fun k => by
      obtain ⟨z, hz⟩ := one k
      have := big k; rw [hz] at this ⊢
      have : z < 2 := by exact_mod_cast this
      exact_mod_cast (by omega : z ≤ 1)
    have out : ∀ A : Finset α, A ⊆ X → ∑ x ∈ A, D x ≤ 2 → ∃ y ∈ X, y ∉ A := by
      intro A hA h2; by_contra hc; push Not at hc
      have : A = X := Subset.antisymm hA hc
      rw [this, tot] at h2; linarith
    obtain ⟨x, hx, -⟩ := out ∅ (empty_subset _) (by simp)
    obtain ⟨k, hk⟩ := cov x hx
    obtain ⟨y, hy, hyk⟩ := out (F k) (sub k) (by linarith [small k])
    obtain ⟨l, hl⟩ := cov y hy
    have ukl := un (F k) (F l)
    have nkl := nn ((inter_subset_left (s₂ := F l)).trans (sub k))
    obtain ⟨z, hz, hzn⟩ := out (F k ∪ F l) (union_subset (sub k) (sub l))
      (by linarith [small k, small l])
    obtain ⟨m, hm⟩ := cov z hz
    rw [mem_union, not_or] at hzn
    have e1 := str k l y hl hyk
    have e2 := str k m z hm hzn.1
    have e3 := str l m z hm hzn.2
    have nkm := nn ((inter_subset_left (s₂ := F m)).trans (sub k))
    have ukm := un (F k ∪ F l) (F m)
    have c := mono (union_subset (union_subset (sub k) (sub l)) (sub m)) Subset.rfl
    have i1 : ∑ x ∈ (F k ∪ F l) ∩ F m, D x ≤ ∑ x ∈ F k ∩ F m, D x + ∑ x ∈ F l ∩ F m, D x := by
      rw [union_inter_distrib_right, ← un]
      have : F k ∩ F m ∩ (F l ∩ F m) ⊆ X := fun y hy =>
        sub k (mem_inter.mp (mem_inter.mp hy).1).1
      linarith [nn this]
    -- the weight of `F k` is one
    have fk : 1 ≤ ∑ x ∈ F k, D x := by
      obtain ⟨w, hw⟩ := one k
      have p : 0 < ∑ x ∈ F k, D x := sum_pos (fun x hx => pos x (sub k hx)) ⟨x, hk⟩
      rw [hw] at p ⊢
      have : 0 < w := by exact_mod_cast p
      exact_mod_cast (by omega : 1 ≤ w)
    linarith [small l, small m]

namespace Sites

variable {N : Finset (V → ℤ)} {D : (V → ℤ) → ℝ} {δ : V → V → ℕ} {ν : ℕ}

omit [DecidableEq V] in
/-- A nonnegative function with the weighted sum `0` is `0` on `N`. -/
theorem vanish (h : Sites N D δ ν) {φ : (V → ℤ) → ℝ} (nn : ∀ x ∈ N, 0 ≤ φ x)
    (e : ∑ x ∈ N, D x * φ x ≤ 0) {x : V → ℤ} (hx : x ∈ N) : φ x = 0 := by
  have a : ∀ y ∈ N, 0 ≤ D y * φ y := fun y hy => mul_nonneg (h.pos y hy).le (nn y hy)
  have b := (sum_eq_zero_iff_of_nonneg a).mp (le_antisymm e (sum_nonneg a)) x hx
  exact (mul_eq_zero.mp b).resolve_left (h.pos x hx).ne'

omit [DecidableEq V] in
theorem inter (h : Sites N D δ ν) (i k l : V) :
    ∑ x ∈ N, D x * (sepBy i k x * sepBy i l x) = ((δ i k : ℝ) + δ i l - δ k l) / 2 := by
  rw [← h.dist, ← h.dist, ← h.dist, ← sum_add_distrib, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun x hx => ?_
  rcases h.sign x hx i with a | a <;> rcases h.sign x hx k with b | b <;>
    rcases h.sign x hx l with c | c <;> simp [sepBy, a, b, c]

omit [DecidableEq V] in
theorem self (h : Sites N D δ ν) (i : V) : δ i i = 0 := by
  have := h.dist i i
  simp only [sepBy, ite_true, mul_zero, sum_const_zero] at this
  exact_mod_cast this.symm

omit [DecidableEq V] in
theorem comm (h : Sites N D δ ν) (i j : V) : δ i j = δ j i := by
  have a := h.dist i j
  have b := h.dist j i
  have : ∀ x : V → ℤ, sepBy i j x = sepBy j i x := fun x => by simp only [sepBy, eq_comm]
  simp only [this] at a
  exact_mod_cast a.symm.trans b

omit [DecidableEq V] in
theorem tri (h : Sites N D δ ν) (i j k : V) : δ j k ≤ δ i j + δ i k := by
  have a := h.inter i j k
  have : 0 ≤ ∑ x ∈ N, D x * (sepBy i j x * sepBy i k x) := sum_nonneg fun x hx =>
    mul_nonneg (h.pos x hx).le (mul_nonneg (sepBy_nonneg _ _ _) (sepBy_nonneg _ _ _))
  rw [a] at this
  exact_mod_cast (by linarith : (δ j k : ℝ) ≤ δ i j + δ i k)

omit [DecidableEq V] in
theorem zero (h : Sites N D δ ν) {i j : V} (e : δ i j = 0) {x : V → ℤ} (hx : x ∈ N) :
    x i = x j :=
  sepBy_eq_zero.mp (h.vanish (fun x _ => sepBy_nonneg i j x) (by rw [h.dist, e]; simp) hx)

omit [DecidableEq V] in
theorem zero_eq (h : Sites N D δ ν) {i j : V} (e : δ i j = 0) (k : V) : δ i k = δ j k := by
  have a := h.tri i j k
  have b := h.tri j i k
  rw [h.comm j i] at b; omega

omit [DecidableEq V] in
/-- A set of weight `1` is contained in the others or disjoint from them. -/
theorem atom (h : Sites N D δ ν) {i j : V} (e : δ i j = 1) (k : V) :
    (∀ x ∈ N, sepBy i j x * sepBy i k x = 0) ∨ (∀ x ∈ N, sepBy i j x * sepBy i k x = sepBy i j x) := by
  have a := h.inter i j k
  have p := h.even i j k
  have t1 := h.tri i j k
  have t2 := h.tri j i k
  rw [h.comm j i] at t2
  rw [e] at a p t1 t2
  obtain ⟨m, hm⟩ := p
  rcases (by omega : δ j k = 1 + δ i k ∨ δ i k = 1 + δ j k) with c | c
  · left; intro x hx
    refine h.vanish (φ := fun x => sepBy i j x * sepBy i k x)
      (fun x _ => mul_nonneg (sepBy_nonneg _ _ _) (sepBy_nonneg _ _ _)) ?_ hx
    rw [a, c]; push_cast; linarith
  · right; intro x hx
    have := h.vanish (φ := fun x => sepBy i j x - sepBy i j x * sepBy i k x)
      (fun x _ => by nlinarith [sepBy_nonneg i j x, sepBy_le i k x]) (by
        simp only [mul_sub, sum_sub_distrib]
        rw [a, h.dist, e, c]; push_cast; linarith) hx
    linarith

omit [DecidableEq V] in
/-- Two sites at the distance `1` from a site have the distance `0`. -/
theorem nbr (h : Sites N D δ ν) {i j k : V} (e : δ i j = 1) (f : δ i k = 1) : δ j k = 0 := by
  classical
  by_contra hne
  have m2 : (4 : ℝ) ≤ ν := by exact_mod_cast h.four
  have t := h.tri i j k
  obtain ⟨m, hm⟩ := h.even i j k
  have d2 : δ j k = 2 := by omega
  -- the two sets of weight one are disjoint
  have dis : ∀ x ∈ N, sepBy i j x * sepBy i k x = 0 := fun x hx =>
    h.vanish (φ := fun x => sepBy i j x * sepBy i k x)
      (fun x _ => mul_nonneg (sepBy_nonneg _ _ _) (sepBy_nonneg _ _ _))
      (by rw [h.inter, e, f, d2]; norm_num) hx
  set X := N.filter fun x => x i = x j ∧ x i = x k with hX
  let F : V → Finset (V → ℤ) := fun l => X.filter fun x => x i ≠ x l
  have ind : ∀ x ∈ N, (if x i = x j ∧ x i = x k then (1 : ℝ) else 0) = 1 - sepBy i j x - sepBy i k x := by
    intro x hx
    have := dis x hx
    unfold sepBy at this ⊢
    split_ifs at this ⊢ <;> simp_all
  refine no_cover (X := X) (D := D) (ε := 1 / (ν : ℝ)) (fun x hx => h.pos x (mem_filter.mp hx).1)
    (by positivity) ?_ ?_ F (fun l => filter_subset _ _) ?_ ?_
  · rw [div_lt_one (by linarith)]; linarith
  · have : ∑ x ∈ X, D x = ∑ x ∈ N, (D x - D x * sepBy i j x - D x * sepBy i k x) := by
      rw [hX, sum_filter]
      refine sum_congr rfl fun x hx => ?_
      have := ind x hx
      split_ifs at this ⊢ <;> linear_combination D x * this
    rw [this, sum_sub_distrib, sum_sub_distrib, h.total, h.dist, h.dist, e, f]; push_cast; ring
  · intro l l'
    have : ∑ x ∈ F l ∩ F l', D x = ∑ x ∈ N, (D x * (sepBy i l x * sepBy i l' x)
        - D x * (sepBy i j x * sepBy i l x * sepBy i l' x) - D x * (sepBy i k x * sepBy i l x * sepBy i l' x)) := by
      have : F l ∩ F l' = N.filter fun x => (x i = x j ∧ x i = x k) ∧ x i ≠ x l ∧ x i ≠ x l' := by
        ext x; simp only [F, hX, mem_inter, mem_filter]; tauto
      rw [this, sum_filter]
      refine sum_congr rfl fun x hx => ?_
      have a := ind x hx
      have b : (if x i ≠ x l ∧ x i ≠ x l' then (1 : ℝ) else 0) = sepBy i l x * sepBy i l' x := by
        unfold sepBy; by_cases a : x i = x l <;> by_cases b : x i = x l' <;> simp [a, b]
      have c : (if (x i = x j ∧ x i = x k) ∧ x i ≠ x l ∧ x i ≠ x l' then D x else 0)
          = D x * ((if x i = x j ∧ x i = x k then (1 : ℝ) else 0)
            * (if x i ≠ x l ∧ x i ≠ x l' then (1 : ℝ) else 0)) := by
        by_cases u : (x i = x j ∧ x i = x k) <;> by_cases w : (x i ≠ x l ∧ x i ≠ x l')
        · rw [ite_eq_left ⟨u, w⟩, ite_eq_left u, ite_eq_left w]; ring
        · rw [ite_eq_right (fun q => w q.2), ite_eq_right w]; ring
        · rw [ite_eq_right (fun q => u q.1), ite_eq_right u]; ring
        · rw [ite_eq_right (fun q => u q.1), ite_eq_right u]; ring
      rw [c, a, b]; ring
    rw [this, sum_sub_distrib, sum_sub_distrib]
    -- each of the three sums is a whole number
    have whole : ∀ a b, ∃ z : ℤ, ∑ x ∈ N, D x * (sepBy i a x * sepBy i b x) = z := by
      intro a b
      obtain ⟨q, hq⟩ := h.even i a b
      refine ⟨(q : ℤ) - δ a b, ?_⟩
      rw [h.inter]
      have : (δ i a : ℝ) + δ a b + δ i b = q + q := by exact_mod_cast hq
      push_cast; linarith
    have three : ∀ a, δ i a = 1 →
        ∃ z : ℤ, ∑ x ∈ N, D x * (sepBy i a x * sepBy i l x * sepBy i l' x) = z := by
      intro a ha
      rcases h.atom ha l with q | q
      · refine ⟨0, ?_⟩
        rw [Int.cast_zero]
        exact sum_eq_zero fun x hx => by rw [q x hx]; ring
      · obtain ⟨z, hz⟩ := whole a l'
        refine ⟨z, ?_⟩
        rw [← hz]
        exact sum_congr rfl fun x hx => by rw [q x hx]
    obtain ⟨z1, h1⟩ := whole l l'
    obtain ⟨z2, h2⟩ := three j e
    obtain ⟨z3, h3⟩ := three k f
    exact ⟨z1 - z2 - z3, by rw [h1, h2, h3]; push_cast; ring⟩
  · intro x hx
    have hN := (mem_filter.mp hx).1
    by_contra hc; push Not at hc
    have all : ∀ l, x l = x i := fun l => by
      by_contra hl; exact hc l (mem_filter.mpr ⟨hx, fun q => hl q.symm⟩)
    have b := h.bal x hN
    rw [sum_congr rfl fun l _ => all l, sum_const, card_univ, h.card, nsmul_eq_mul] at b
    have := h.four
    rcases h.sign x hN i with q | q <;> rw [q] at b <;> push_cast at b <;> omega

/-! ### The number of sites at each distance -/

/-- The sites at an odd distance. -/
def odd (δ : V → V → ℕ) (i : V) : Finset V := univ.filter fun j => δ i j = 1 ∨ δ i j = 3
/-- The sites at the distance `0` or `1`. -/
def unit (δ : V → V → ℕ) (i : V) : Finset V := univ.filter fun j => δ i j = 0 ∨ δ i j = 1

omit [DecidableEq V] in
theorem mem_unit {i j : V} : j ∈ unit δ i ↔ δ i j = 0 ∨ δ i j = 1 := by simp [unit]
omit [DecidableEq V] in
theorem mem_odd {i j : V} : j ∈ odd δ i ↔ δ i j = 1 ∨ δ i j = 3 := by simp [odd]

omit [DecidableEq V] in
theorem odd_card (h : Sites N D δ ν) (i : V) : (odd δ i).card = 2 + 2 * (unit δ i).card := by
  have a := h.row i
  have b : ∑ j, δ i j + 2 * (unit δ i).card = 2 * Fintype.card V + (odd δ i).card := by
    rw [unit, odd, card_filter, card_filter, mul_sum, ← sum_add_distrib, ← card_univ,
      card_eq_sum_ones, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have := h.le i j
    rcases (by omega : δ i j = 0 ∨ δ i j = 1 ∨ δ i j = 2 ∨ δ i j = 3) with q | q | q | q <;>
      simp [q]
  rw [a, h.card] at b; omega

omit [DecidableEq V] in
theorem unit_eq (h : Sites N D δ ν) {i j : V} (hj : j ∈ unit δ i) : unit δ j = unit δ i := by
  ext k
  rw [mem_unit, mem_unit]
  rcases mem_unit.mp hj with q | q
  · rw [h.zero_eq q]
  · have q' := q; rw [h.comm] at q'
    constructor
    · rintro (r | r)
      · right; rw [h.comm i k, ← h.zero_eq r i]; exact q'
      · left; exact h.nbr q' r
    · rintro (r | r)
      · right; rw [h.comm j k, ← h.zero_eq r j]; exact q
      · left; exact h.nbr q r

omit [DecidableEq V] in
theorem odd_cases (h : Sites N D δ ν) (i k : V) :
    (k ∉ odd δ i ∧ (odd δ k) = odd δ i) ∨ (k ∈ odd δ i ∧ ∀ l, l ∈ odd δ k ↔ l ∉ odd δ i) := by
  have p := h.le i k
  by_cases hk : k ∈ odd δ i
  · refine Or.inr ⟨hk, fun l => ?_⟩
    rw [mem_odd] at hk ⊢; rw [mem_odd]
    obtain ⟨m, hm⟩ := h.even i k l
    have := h.le k l; have := h.le i l; omega
  · refine Or.inl ⟨hk, ?_⟩
    ext l
    rw [mem_odd] at hk ⊢; rw [mem_odd]
    obtain ⟨m, hm⟩ := h.even i k l
    have := h.le k l; have := h.le i l; omega

omit [DecidableEq V] in
theorem odd_compl (h : Sites N D δ ν) {i k : V} (hk : k ∈ odd δ i) :
    (odd δ i).card + (odd δ k).card = 4 * ν := by
  classical
  have := (h.odd_cases i k).resolve_left fun q => q.1 hk
  have e : odd δ k = (odd δ i)ᶜ := by ext l; rw [mem_compl]; exact this.2 l
  rw [e, card_compl, h.card]
  have := card_le_univ (odd δ i); rw [h.card] at this; omega

/-- If a set is a union of units and all its units have `m` elements, `m` divides its
number of elements. -/
theorem dvd_units (h : Sites N D δ ν) {m : ℕ} {P : Finset V} (c : ∀ i ∈ P, (unit δ i).card = m)
    (sub : ∀ i ∈ P, unit δ i ⊆ P) : m ∣ P.card := by
  rw [card_eq_sum_card_image (unit δ) P]
  refine dvd_sum fun b hb => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
  have : (P.filter fun j => unit δ j = unit δ i) = unit δ i := by
    ext j
    rw [mem_filter]
    constructor
    · rintro ⟨-, e⟩; rw [← e]; exact mem_unit.mpr (Or.inl (h.self j))
    · intro hj; exact ⟨sub i hi hj, h.unit_eq hj⟩
  rw [this, c i hi]

omit [DecidableEq V] in
/-- A balanced pattern has the value of site `i` at half of the sites. -/
theorem half (h : Sites N D δ ν) {x : V → ℤ} (hx : x ∈ N) (i : V) :
    (univ.filter fun j => x j = x i).card = 2 * ν := by
  have b := h.bal x hx
  have : ∑ v, x v = ∑ v, x i * ((if x v = x i then 2 else 0) + (-1 : ℤ)) :=
    sum_congr rfl fun v _ => by
      rcases h.sign x hx v with e | e <;> rcases h.sign x hx i with f | f <;> simp [e, f]
  rw [this, ← mul_sum, sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ,
    h.card] at b
  simp only [nsmul_eq_mul] at b; push_cast at b
  rcases mul_eq_zero.mp b with q | q
  · rcases h.sign x hx i with f | f <;> omega
  · omega

/-- There are no two sites at the distance `1`. -/
theorem no_one (h : Sites N D δ ν) (i j : V) : δ i j ≠ 1 := by
  intro e
  have v4 := h.four
  have m2 : (4 : ℝ) ≤ ν := by exact_mod_cast v4
  have hj : j ∈ odd δ i := mem_odd.mpr (Or.inl e)
  have hu : unit δ j = unit δ i := h.unit_eq (mem_unit.mpr (Or.inr e))
  have a := h.odd_card i
  have b := h.odd_card j
  have c := h.odd_compl hj
  rw [hu] at b
  have all : ∀ k, (unit δ k).card = ν - 1 := by
    intro k
    have d := h.odd_card k
    rcases h.odd_cases i k with q | q
    · rw [q.2] at d; omega
    · have := h.odd_compl q.1; omega
  have dv : (ν - 1) ∣ 4 * ν := by
    have := h.dvd_units (P := univ) (fun k _ => all k) (fun k _ => subset_univ _)
    rwa [card_univ, h.card] at this
  have v5 : ν = 5 := by
    obtain ⟨t, rfl⟩ : ∃ t, ν = t + 1 := ⟨ν - 1, by omega⟩
    rw [Nat.add_sub_cancel] at dv
    have d : t ∣ 4 := (Nat.dvd_add_right (Dvd.intro_left 4 rfl : t ∣ 4 * t)).mp (by
      simpa [mul_add] using dv)
    have := Nat.le_of_dvd (by norm_num) d
    interval_cases t <;> omega
  subst v5
  -- a pattern that does not separate `i` and `j`
  obtain ⟨x, hx, hxe⟩ : ∃ x ∈ N, x i = x j := by
    by_contra hc; push Not at hc
    have q := h.dist i j
    rw [e, sum_congr rfl fun x hx => by rw [sepBy_eq_one.mpr (hc x hx), mul_one], h.total] at q
    norm_num at q
  -- it does not separate any two sites at the distance one
  have key : ∀ k l, δ i k = 0 ∨ δ i k = 2 → δ k l = 1 → x k = x l := by
    intro k l hk hl
    have lk := hl; rw [h.comm] at lk
    rcases hk with hk | hk
    · have : δ i l = 1 := by rw [h.zero_eq hk]; exact hl
      rw [← h.zero hk hx, ← h.zero (h.nbr e this) hx, hxe]
    · obtain ⟨m, hm⟩ := h.even i k l
      have i3 : δ i l = 3 := by
        have := h.le i l
        rcases (by omega : δ i l = 1 ∨ δ i l = 3) with q | q
        · rw [h.comm] at q
          have := h.nbr q lk; omega
        · exact q
      have j3 : δ j k = 3 := by
        obtain ⟨m, hm⟩ := h.even i j k
        have := h.le j k
        rcases (by omega : δ j k = 1 ∨ δ j k = 3) with q | q
        · have e' := e; rw [h.comm] at e'
          have := h.nbr e' q; omega
        · exact q
      have j2 : δ j l = 2 := by
        obtain ⟨m, hm⟩ := h.even i j l
        have := h.le j l
        rcases (by omega : δ j l = 0 ∨ δ j l = 2) with q | q
        · have := h.zero_eq q k; rw [h.comm l k] at this; omega
        · exact q
      have s : sepBy i l x + sepBy i k x * sepBy i j x - sepBy i l x * sepBy i k x - sepBy i l x * sepBy i j x = 0 := by
        refine h.vanish (φ := fun x => sepBy i l x + sepBy i k x * sepBy i j x - sepBy i l x * sepBy i k x
          - sepBy i l x * sepBy i j x) (fun y _ => ?_) ?_ hx
        · rcases sepBy_or i l y with a | a <;> rcases sepBy_or i k y with b | b <;>
            rcases sepBy_or i j y with c | c <;> simp only [a, b, c] <;> norm_num
        · simp only [mul_add, mul_sub, sum_sub_distrib, sum_add_distrib]
          rw [h.dist, h.inter, h.inter, h.inter, h.comm k j, h.comm l k, h.comm l j, i3, hk, e, j3,
            hl, j2]
          norm_num
      rw [sepBy_eq_zero.mpr hxe] at s
      have s' : sepBy i l x * (1 - sepBy i k x) = 0 := by linarith
      -- the set of `k` is contained in the set of `l`
      have r : sepBy i k x - sepBy i k x * sepBy i l x = 0 :=
        h.vanish (φ := fun x => sepBy i k x - sepBy i k x * sepBy i l x)
          (fun y _ => by nlinarith [sepBy_nonneg i k y, sepBy_le i l y]) (by
            simp only [mul_sub, sum_sub_distrib]
            rw [h.dist, h.inter, hk, i3, hl]; norm_num) hx
      by_cases q : x i = x k
      · rw [sepBy_eq_zero.mpr q] at s'
        have : sepBy i l x = 0 := by linarith
        rw [← q, sepBy_eq_zero.mp this]
      · rw [sepBy_eq_one.mpr q] at r
        have : sepBy i l x = 1 := by linarith
        have := sepBy_eq_one.mp this
        rcases h.sign x hx i with a | a <;> rcases h.sign x hx k with b | b <;>
          rcases h.sign x hx l with c | c <;> simp_all
  have con : ∀ k, ∀ l ∈ unit δ k, x l = x k := by
    intro k l hl
    rcases mem_unit.mp hl with q | q
    · exact (h.zero q hx).symm
    · have := h.le i k
      have := h.le i l
      obtain ⟨m, hm⟩ := h.even i k l
      rcases (by omega : (δ i k = 0 ∨ δ i k = 2) ∨ (δ i l = 0 ∨ δ i l = 2)) with r | r
      · exact (key k l r q).symm
      · exact key l k r (by rw [h.comm]; exact q)
  have := h.dvd_units (P := univ.filter fun j => x j = x i) (fun k _ => all k) (fun k hk l hl => by
    rw [mem_filter] at hk ⊢; exact ⟨mem_univ l, (con k l hl).trans hk.2⟩)
  rw [h.half hx] at this
  norm_num at this

omit [DecidableEq V] in
theorem unit_zero (h1 : ∀ i j : V, δ i j ≠ 1) {i j : V} : j ∈ unit δ i ↔ δ i j = 0 := by
  rw [mem_unit]; have := h1 i j; tauto

/-- One block of 14 sites and five blocks of 6 sites are not possible. -/
theorem no_big (h : Sites N D δ ν) (h1 : ∀ i j, δ i j ≠ 1) (i : V) (v : ν = 11)
    (ci : (unit δ i).card = 14) (cl : ∀ l ∈ odd δ i, (unit δ l).card = 6)
    (ev : ∀ k, k ∉ odd δ i → δ i k = 0) : False := by
  subst v
  obtain ⟨x, hx⟩ : N.Nonempty := by
    by_contra hc
    have := h.total
    rw [not_nonempty_iff_eq_empty.mp hc] at this; norm_num at this
  have a := h.half hx i
  have dv : 6 ∣ ((odd δ i).filter fun j => x j = x i).card := by
    refine h.dvd_units (fun l hl => cl l (mem_filter.mp hl).1) fun l hl m hm => ?_
    rw [mem_filter] at hl ⊢
    have z := (unit_zero h1).mp hm
    refine ⟨?_, (h.zero z hx).symm.trans hl.2⟩
    have := h.zero_eq z i
    rw [mem_odd, h.comm i m, ← this, h.comm l i]; exact mem_odd.mp hl.1
  have e : (univ.filter fun j => x j = x i)
      = unit δ i ∪ (odd δ i).filter fun j => x j = x i := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro q
      by_cases o : j ∈ odd δ i
      · exact Or.inr ⟨o, q⟩
      · exact Or.inl ((unit_zero h1).mpr (ev j o))
    · rintro (q | q)
      · exact (h.zero ((unit_zero h1).mp q) hx).symm
      · exact q.2
  have dj : Disjoint (unit δ i) ((odd δ i).filter fun j => x j = x i) := by
    rw [disjoint_left]; intro j p q
    have p := (unit_zero h1).mp p
    have := mem_odd.mp (mem_filter.mp q).1; omega
  rw [e, card_union_of_disjoint dj, ci] at a
  omega

/-- One block of 6 sites and seven blocks of 2 sites need at least 21 patterns. -/
theorem many (h : Sites N D δ ν) (h1 : ∀ i j, δ i j ≠ 1) (i : V) (v : ν = 5)
    (ci : (unit δ i).card = 6) (cl : ∀ l ∈ odd δ i, (unit δ l).card = 2)
    (ev : ∀ k, k ∉ odd δ i → δ i k = 0) : 21 ≤ N.card := by
  subst v
  have cB : (odd δ i).card = 14 := by rw [h.odd_card, ci]
  have d3 : ∀ j ∈ odd δ i, δ i j = 3 := fun j hj => (mem_odd.mp hj).resolve_left (h1 i j)
  -- the block of a site of the odd part lies in this part
  have inB : ∀ l ∈ odd δ i, ∀ m ∈ unit δ l, m ∈ odd δ i := by
    intro l hl m hm
    have := h.zero_eq ((unit_zero h1).mp hm) i
    rw [mem_odd, h.comm i m, ← this, h.comm l i]; exact mem_odd.mp hl
  let Q : Finset (V × V) := (odd δ i ×ˢ odd δ i).filter fun q => q.2 ∉ unit δ q.1
  have sub : ∀ C : Finset V, (∀ j ∈ C, unit δ j ⊆ C) → (∀ j ∈ C, (unit δ j).card = 2) →
      ((C ×ˢ C).filter fun q => q.2 ∉ unit δ q.1).card = C.card * (C.card - 2) := by
    intro C s2 c2
    rw [card_filter, sum_product, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun j hj => ?_
    rw [← card_filter]
    change (C.filter fun l => l ∉ unit δ j).card = _
    rw [← sdiff_eq_filter, card_sdiff_of_subset (s2 j hj), c2 j hj]
  have cQ : Q.card = 168 := by
    have := sub (odd δ i) (fun j hj m hm => inB j hj m hm) cl
    rw [cB] at this; exact this
  have cov : Q ⊆ N.biUnion fun x => Q.filter fun q => x q.1 = x i ∧ x q.2 = x i := by
    rintro ⟨j, l⟩ hq
    obtain ⟨hm, hn⟩ := mem_filter.mp hq
    obtain ⟨hj, hl⟩ := mem_product.mp hm
    have two : δ j l = 2 := by
      have a := d3 j hj; have b := d3 l hl
      simp only at hn
      have c : δ j l ≠ 0 := fun q => hn ((unit_zero h1).mpr q)
      obtain ⟨m, hm⟩ := h.even i j l
      have := h.le j l; omega
    have pos : 0 < ∑ x ∈ N, D x * ((1 - sepBy i j x) * (1 - sepBy i l x)) := by
      have : ∑ x ∈ N, D x * ((1 - sepBy i j x) * (1 - sepBy i l x)) = ∑ x ∈ N, D x
          - ∑ x ∈ N, D x * sepBy i j x - ∑ x ∈ N, D x * sepBy i l x
          + ∑ x ∈ N, D x * (sepBy i j x * sepBy i l x) := by
        rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => by ring
      rw [this, h.total, h.dist, h.dist, h.inter, d3 j hj, d3 l hl, two]; norm_num
    obtain ⟨x, hx, hp⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
    have a : sepBy i j x ≠ 1 := fun q => hp (by rw [q]; ring)
    have b : sepBy i l x ≠ 1 := fun q => hp (by rw [q]; ring)
    refine mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hq, ?_, ?_⟩⟩
    · exact (sepBy_eq_zero.mp ((sepBy_or i j x).resolve_right a)).symm
    · exact (sepBy_eq_zero.mp ((sepBy_or i l x).resolve_right b)).symm
  have each : ∀ x ∈ N, (Q.filter fun q => x q.1 = x i ∧ x q.2 = x i).card ≤ 8 := by
    intro x hx
    set C := (odd δ i).filter fun j => x j = x i with hC
    have e : (Q.filter fun q => x q.1 = x i ∧ x q.2 = x i)
        = (C ×ˢ C).filter fun q => q.2 ∉ unit δ q.1 := by
      ext ⟨j, l⟩
      simp only [Q, hC, mem_filter, mem_product]; tauto
    have cC : C.card = 4 := by
      have a := h.half hx i
      have e : (univ.filter fun j => x j = x i) = unit δ i ∪ C := by
        ext j
        simp only [hC, mem_filter, mem_univ, true_and, mem_union]
        constructor
        · intro q
          by_cases o : j ∈ odd δ i
          · exact Or.inr ⟨o, q⟩
          · exact Or.inl ((unit_zero h1).mpr (ev j o))
        · rintro (q | q)
          · exact (h.zero ((unit_zero h1).mp q) hx).symm
          · exact q.2
      have dj : Disjoint (unit δ i) C := by
        rw [disjoint_left]; intro j p q
        have p := (unit_zero h1).mp p
        have := mem_odd.mp (mem_filter.mp q).1; omega
      rw [e, card_union_of_disjoint dj, ci] at a
      omega
    rw [e, sub C (fun j hj m hm => ?_) (fun j hj => cl j (mem_filter.mp hj).1), cC]
    obtain ⟨p, q⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨inB j p m hm, (h.zero ((unit_zero h1).mp hm) hx).symm.trans q⟩
  have := (card_le_card cov).trans (card_biUnion_le_card_mul _ _ _ each)
  omega

/-- The block sizes. -/
theorem _root_.PVGEight.block_sizes {m k a b ν : ℕ} (v : 4 ≤ ν) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (h1 : 2 + 2 * k = m * a) (h2 : 2 + 2 * m = k * b) (h3 : m + k + 2 = 2 * ν) :
    (a = 1 ∧ ((m = 6 ∧ k = 2 ∧ ν = 5) ∨ (m = 14 ∧ k = 6 ∧ ν = 11))) ∨
    (b = 1 ∧ ((k = 6 ∧ m = 2 ∧ ν = 5) ∨ (k = 14 ∧ m = 6 ∧ ν = 11))) := by
  have core : ∀ {m k b : ℕ}, 1 ≤ k → 2 + 2 * k = m → 2 + 2 * m = k * b → m + k + 2 = 2 * ν →
      (m = 6 ∧ k = 2 ∧ ν = 5) ∨ (m = 14 ∧ k = 6 ∧ ν = 11) := by
    intro m k b hk h1 h2 h3
    have d : k ∣ 6 := by
      have : k ∣ 4 * k + 6 := ⟨b, by rw [← h2, ← h1]; ring⟩
      exact (Nat.dvd_add_right (Dvd.intro_left 4 rfl)).mp this
    have := Nat.le_of_dvd (by norm_num) d
    interval_cases k <;> omega
  have a0 : a ≠ 0 := by rintro rfl; omega
  have b0 : b ≠ 0 := by rintro rfl; omega
  by_cases a1 : a = 1
  · subst a1; exact Or.inl ⟨rfl, core hk (by omega) h2 h3⟩
  by_cases b1 : b = 1
  · subst b1; exact Or.inr ⟨rfl, core hm (by omega) h1 (by omega)⟩
  exfalso
  by_cases a2 : a = 2
  · subst a2; omega
  by_cases b2 : b = 2
  · subst b2; omega
  have a3 : m * 3 ≤ m * a := Nat.mul_le_mul_left _ (by omega)
  have b3 : k * 3 ≤ k * b := Nat.mul_le_mul_left _ (by omega)
  omega

/-- **The result of this file.** Only 20 sites are possible. Then there are two sites at the
distance `0`, and at least 21 patterns. -/
theorem main (h : Sites N D δ ν) :
    ν = 5 ∧ 21 ≤ N.card ∧ ∃ i j : V, i ≠ j ∧ δ i j = 0 := by
  have h1 := h.no_one
  have v4 := h.four
  obtain ⟨i⟩ : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.card]; omega)
  have ui : ∀ k, 1 ≤ (unit δ k).card := fun k =>
    card_pos.mpr ⟨k, mem_unit.mpr (Or.inl (h.self k))⟩
  obtain ⟨j, hj⟩ : (odd δ i).Nonempty := card_pos.mp (by rw [h.odd_card]; omega)
  have oi := h.odd_card i
  have oj := h.odd_card j
  have cc := h.odd_compl hj
  have hi : i ∈ odd δ j := by rw [mem_odd, h.comm]; exact mem_odd.mp hj
  -- all blocks in one part have the same size
  have same : ∀ {i j : V}, j ∈ odd δ i → ∀ l ∈ odd δ i, (unit δ l).card = (unit δ j).card := by
    intro i j hj l hl
    have := h.odd_compl hj; have := h.odd_compl hl
    have := h.odd_card l; have := h.odd_card j; omega
  have cl : ∀ {i l m : V}, l ∈ odd δ i → m ∈ unit δ l → m ∈ odd δ i := by
    intro i l m hl hm
    have := h.zero_eq ((unit_zero h1).mp hm) i
    rw [mem_odd, h.comm i m, ← this, h.comm l i]; exact mem_odd.mp hl
  obtain ⟨b, hb⟩ : (unit δ j).card ∣ (odd δ i).card :=
    h.dvd_units (same hj) fun l hl m hm => cl hl hm
  obtain ⟨a, ha⟩ : (unit δ i).card ∣ (odd δ j).card :=
    h.dvd_units (same hi) fun l hl m hm => cl hl hm
  -- a part with only one block
  have single : ∀ {i j : V}, j ∈ odd δ i → (odd δ j).card = (unit δ i).card →
      ∀ k, k ∉ odd δ i → δ i k = 0 := by
    intro i j hj hc k hk
    have q := (h.odd_cases i j).resolve_left fun q => q.1 hj
    have s : unit δ i ⊆ odd δ j := fun l hl => (q.2 l).mpr fun hl' => by
      have := (unit_zero h1).mp hl
      have := mem_odd.mp hl'; omega
    have := eq_of_subset_of_card_le s hc.le
    have k' : k ∈ odd δ j := (q.2 k).mpr hk
    rw [← this] at k'
    exact (unit_zero h1).mp k'
  have two : ∀ i, (unit δ i).card = 6 → ∃ i j : V, i ≠ j ∧ δ i j = 0 := by
    intro i hc
    obtain ⟨j, hj, hne⟩ := exists_mem_ne (by omega : 1 < (unit δ i).card) i
    exact ⟨i, j, hne.symm, (unit_zero h1).mp hj⟩
  rw [oj] at ha; rw [oi] at hb
  rcases block_sizes v4 (ui i) (ui j) ha hb (by omega) with ⟨rfl, q⟩ | ⟨rfl, q⟩
  · have ev := single hj (by omega)
    rcases q with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩
    · exact ⟨q3, h.many h1 i q3 q1 (fun l hl => (same hj l hl).trans q2) ev, two i q1⟩
    · exact (h.no_big h1 i q3 q1 (fun l hl => (same hj l hl).trans q2) ev).elim
  · have ev := single hi (by omega)
    rcases q with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩
    · exact ⟨q3, h.many h1 j q3 q1 (fun l hl => (same hi l hl).trans q2) ev, two j q1⟩
    · exact (h.no_big h1 j q3 q1 (fun l hl => (same hi l hl).trans q2) ev).elim

end Sites

end PVGEight
