import LeanCheck.PVGEightBlocks

/-!
# At least `n + 9` patterns when `n ≡ 2 (mod 4)` and `n ≥ 18`

Main results:
* `IsPairLaw.lower_nine`: at least `n + 9` patterns; fairness of the bits is not assumed;
* `IsPairLaw.lower_nine_classes`: at least `n + 9` classes `{x, -x}`;
* `S_eighteen'`, `S_twentytwo'`, `S_twentysix'`: the bounds for 18, 22 and 26 sites.
-/

open Finset

namespace PVGEight

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s : Finset (V → ℤ)} {p : (V → ℤ) → ℝ}

/-- The sum of a pattern over a block. -/
def bsum (x : V → ℤ) (b : Finset V) : ℤ := ∑ i ∈ b, x i

/-- The sum of the squares of the block sums. -/
def sqs (s : Finset (V → ℤ)) (x : V → ℤ) : ℤ := ∑ b ∈ blocks s, bsum x b ^ 2

theorem IsPairLaw.sqs_eq (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) (hs : s.card = 4 * m + 10) (x : V → ℤ) :
    sqs s x = ∑ i, ∑ j ∈ bl s i, x i * x j := by
  rw [← h.sum_blocks hm m4 hs, sqs]
  refine sum_congr rfl fun b hb => ?_
  rw [bsum, pow_two, sum_mul_sum]
  exact sum_congr rfl fun i hi => by rw [← h.eq_bl hm m4 hs hb hi]

theorem IsPairLaw.sum_sqs (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) (hs : s.card = 4 * m + 10) :
    ∑ x ∈ s, (sqs s x : ℝ) = (4 * m + 2) * (6 * m + 6) := by
  have e : ∑ x ∈ s, sqs s x = ∑ i, ∑ j ∈ bl s i, gram s i j := by
    simp only [h.sqs_eq hm m4 hs, gram]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have g : ∀ i, ∑ j ∈ bl s i, gram s i j = 6 * m + 6 := by
    intro i
    rw [← add_sum_erase _ _ (h.self_mem_bl i), h.gram_self,
      sum_congr rfl fun j hj => (h.gram_two hm m4 hs (ne_of_mem_erase hj).symm).resolve_right
        (mem_bl.mp (mem_of_mem_erase hj)), sum_const, card_erase_of_mem (h.self_mem_bl i),
      h.bl_card hm m4 hs, hs]
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
    simp only [nsmul_eq_mul]
    have : t + 2 - 1 - 1 = t := by omega
    rw [this]; push_cast; ring
  rw [sum_congr rfl fun i _ => g i, sum_const, card_univ, hm] at e
  simp only [nsmul_eq_mul] at e
  exact_mod_cast e

theorem IsPairLaw.sum_qsqs (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) (hs : s.card = 4 * m + 10) :
    ∑ x ∈ s, qw m p x * (sqs s x : ℝ) = (4 * m + 2) * (3 * m - 3 / m) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have e : ∑ x ∈ s, qw m p x * (sqs s x : ℝ) = ∑ i, ∑ j ∈ bl s i, bf s m p i j := by
    simp only [h.sqs_eq hm m4 hs, bf]
    push_cast
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have g : ∀ i, ∑ j ∈ bl s i, bf s m p i j = 3 * m - 3 / m := by
    intro i
    have g2 : ∀ j ∈ (bl s i).erase i, bf s m p i j = 3 + 1 / m := by
      intro j hj
      have := (h.gram_two hm m4 hs (ne_of_mem_erase hj).symm).resolve_right
        (mem_bl.mp (mem_of_mem_erase hj))
      rw [h.bf_eq hm m4 (ne_of_mem_erase hj).symm, this]; push_cast; ring
    rw [← add_sum_erase _ _ (h.self_mem_bl i), h.bf_self m4 hs, sum_congr rfl g2, sum_const,
      card_erase_of_mem (h.self_mem_bl i), h.bl_card hm m4 hs]
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
    have : t + 2 - 1 - 1 = t := by omega
    rw [this, nsmul_eq_mul]; push_cast at m0 ⊢; field_simp; ring
  rw [e, sum_congr rfl fun i _ => g i, sum_const, card_univ, hm, nsmul_eq_mul]
  push_cast; ring

omit [DecidableEq V] in
theorem IsPairLaw.sum_q (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) (hs : s.card = 4 * m + 10) : ∑ x ∈ s, qw m p x = 5 - 1 / m := by
  obtain ⟨i⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [← h.bf_self m4 hs i, bf]
  refine sum_congr rfl fun x hx => ?_
  rcases h.sign x hx i with h1 | h1 <;> simp [h1]

/-- The quadratic form on a vector with sum `0`. -/
theorem IsPairLaw.form (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) (hs : s.card = 4 * m + 10) (v : V → ℝ) (v0 : ∑ i, v i = 0) :
    ∑ y ∈ s, qw m p y * (∑ i, v i * (y i : ℝ)) ^ 2
      = (2 - 2 / m) * ∑ i, v i ^ 2 + 4 * ∑ i, v i * ∑ j ∈ bl s i, v j := by
  have b : ∀ i j, bf s m p i j = (if j = i then (2 - 2 / m : ℝ) else 0) + (-1 + 1 / m)
      + (if gram s i j ≠ -2 then 4 else 0) := by
    intro i j
    by_cases hj : j = i
    · subst hj
      rw [h.bf_self m4 hs, h.gram_self, ite_eq_left rfl, ite_eq_left (by omega)]; ring
    · rw [h.bf_eq hm m4 (Ne.symm hj), ite_eq_right hj]
      rcases h.gram_two hm m4 hs (Ne.symm hj) with g | g <;> rw [g] <;> norm_num; ring
  generalize (-1 + 1 / (m : ℝ)) = c at b
  calc ∑ y ∈ s, qw m p y * (∑ i, v i * (y i : ℝ)) ^ 2
      = ∑ y ∈ s, ∑ i, ∑ j, v i * (v j * (qw m p y * ((y i : ℝ) * (y j : ℝ)))) := by
        refine sum_congr rfl fun y _ => ?_
        rw [pow_two, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, v i * (v j * bf s m p i j) := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun j _ => by rw [bf, mul_sum, mul_sum]
    _ = ∑ i, ((2 - 2 / m) * v i ^ 2 + 4 * (v i * ∑ j ∈ bl s i, v j)) := by
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum]
        have : ∑ j, v j * bf s m p i j
            = v i * (2 - 2 / m) + (∑ j, v j) * c + 4 * ∑ j ∈ bl s i, v j := by
          simp only [b, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
          rw [bl, sum_filter, mul_sum, sum_mul]
          congr 1
          exact sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [this, v0]; ring
    _ = _ := by rw [sum_add_distrib, mul_sum, mul_sum]

/-- The bound for `qw` from the part of `x` that is orthogonal to the blocks. -/
theorem IsPairLaw.q_bound (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) (hs : s.card = 4 * m + 10) {x : V → ℤ} (hx : x ∈ s)
    (D0 : 0 < (4 * m + 2 : ℝ) - sqs s x / (m - 1)) :
    qw m p x * ((4 * m + 2 : ℝ) - sqs s x / (m - 1)) ≤ 2 - 2 / m := by
  have m1 : (4 : ℝ) ≤ m := by exact_mod_cast m4
  have t0 : (0 : ℝ) < m - 1 := by linarith
  set z : V → ℝ := fun i => ∑ j ∈ bl s i, (x j : ℝ) with hz
  set v : V → ℝ := fun i => x i - z i / (m - 1) with hv
  have zb : ∀ i, ∀ j ∈ bl s i, z j = z i := by
    intro i j hj; simp only [hz]; rw [h.bl_eq hm m4 hs hj]
  have cb : ∀ i, ((bl s i).card : ℝ) = m - 1 := by
    intro i; rw [h.bl_card hm m4 hs, Nat.cast_sub (by omega), Nat.cast_one]
  have vb : ∀ i, ∑ j ∈ bl s i, v j = 0 := by
    intro i
    have e : ∑ j ∈ bl s i, z j / (m - 1) = z i := by
      rw [← sum_div, sum_congr rfl (zb i), sum_const, nsmul_eq_mul, cb]
      field_simp
    simp only [hv]
    rw [sum_sub_distrib, e, sub_self]
  have v0 : ∑ i, v i = 0 := by
    rw [← h.sum_blocks hm m4 hs]
    refine sum_eq_zero fun b hb => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    exact vb i
  have vz : ∑ i, v i * z i = 0 := by
    rw [← h.sum_blocks hm m4 hs]
    refine sum_eq_zero fun b hb => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    rw [sum_congr rfl fun j hj => by rw [zb i j hj], ← sum_mul, vb, zero_mul]
  have vx : ∑ i, v i * (x i : ℝ) = (4 * m + 2 : ℝ) - sqs s x / (m - 1) := by
    have e1 : ∑ i, (x i : ℝ) * x i = 4 * m + 2 := by
      have := self_product (h.sign x hx)
      rw [hm] at this; exact_mod_cast this
    have e2 : ∑ i, (x i : ℝ) * z i = sqs s x := by
      rw [h.sqs_eq hm m4 hs]; push_cast
      exact sum_congr rfl fun i _ => by rw [hz, mul_sum]
    rw [← e1, ← e2, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by simp only [hv]; ring
  have vv : ∑ i, v i ^ 2 = (4 * m + 2 : ℝ) - sqs s x / (m - 1) := by
    rw [← vx]
    have : ∑ i, v i ^ 2 = ∑ i, v i * (x i : ℝ) - (∑ i, v i * z i) / (m - 1) := by
      rw [sum_div, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by
        have : v i = x i - z i / (m - 1) := rfl
        rw [pow_two]; nth_rewrite 2 [this]; ring
    rw [this, vz]; ring
  have f := h.form hm m4 hs v v0
  have z4 : ∑ i, v i * ∑ j ∈ bl s i, v j = 0 := sum_eq_zero fun i _ => by rw [vb, mul_zero]
  rw [vv, z4, mul_zero, add_zero] at f
  have one := single_le_sum (f := fun y => qw m p y * (∑ i, v i * (y i : ℝ)) ^ 2)
    (fun y hy => mul_nonneg (h.qw_nonneg hm m4 hy) (sq_nonneg _)) hx
  simp only [f, vx] at one
  refine le_of_mul_le_mul_right ?_ D0
  linarith

theorem IsPairLaw.bsum_total (h : IsPairLaw s p) {m : ℕ} (hm : Fintype.card V = 4 * m + 2)
    (m4 : 4 ≤ m) (hs : s.card = 4 * m + 10) {x : V → ℤ} (hx : x ∈ s) :
    ∑ b ∈ blocks s, bsum x b = 0 := by
  simp only [bsum]
  rw [h.sum_blocks hm m4 hs, h.balanced (by omega) hx]

/-! ### Thirty sites -/

/-- Five numbers with sum `0` and absolute values at most `6`. -/
theorem five_sq {ι : Type*} (t : Finset ι) (ht : t.card = 5) (f : ι → ℤ)
    (hf : ∀ i ∈ t, -6 ≤ f i ∧ f i ≤ 6) (f0 : ∑ i ∈ t, f i = 0) : ∑ i ∈ t, f i ^ 2 ≤ 144 := by
  classical
  have e1 := sum_filter_add_sum_filter_not t (fun i => 0 ≤ f i) f
  have e2 := sum_filter_add_sum_filter_not t (fun i => 0 ≤ f i) (fun i => f i ^ 2)
  have c := card_filter_add_card_filter_not (s := t) (fun i => 0 ≤ f i)
  set P := t.filter fun i => 0 ≤ f i
  set N := t.filter fun i => ¬ 0 ≤ f i
  have p1 : ∑ i ∈ P, f i ≤ P.card * 6 := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i hi => (hf i (mem_filter.mp hi).1).2
  have n1 : ∑ i ∈ N, - f i ≤ N.card * 6 := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i hi => by have := (hf i (mem_filter.mp hi).1).1; omega
  have p2 : ∑ i ∈ P, f i ^ 2 ≤ 6 * ∑ i ∈ P, f i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => by
      have := (hf i (mem_filter.mp hi).1).2; have := (mem_filter.mp hi).2; nlinarith
  have n2 : ∑ i ∈ N, f i ^ 2 ≤ 6 * ∑ i ∈ N, - f i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => by
      have := (hf i (mem_filter.mp hi).1).1; have := not_le.mp (mem_filter.mp hi).2; nlinarith
  rw [sum_neg_distrib] at n1 n2
  rw [ht] at c
  omega

theorem IsPairLaw.not_thirty (h : IsPairLaw s p) (hm : Fintype.card V = 4 * 7 + 2)
    (hs : s.card = 4 * 7 + 10) : False := by
  have m4 : 4 ≤ 7 := by norm_num
  have bc := h.blocks_card hm m4 hs
  have low : ∀ x ∈ s, sqs s x ≤ 144 := by
    intro x hx
    refine five_sq _ (by omega) _ (fun b hb => ?_) (h.bsum_total hm m4 hs hx)
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    have c := h.bl_card hm m4 hs j
    have u : bsum x (bl s j) ≤ (bl s j).card • (1 : ℤ) :=
      sum_le_card_nsmul _ _ _ fun i _ => by rcases h.sign x hx i with h | h <;> simp [h]
    have l : (bl s j).card • (-1 : ℤ) ≤ bsum x (bl s j) :=
      card_nsmul_le_sum _ _ _ fun i _ => by rcases h.sign x hx i with h | h <;> simp [h]
    rw [c] at u l
    simp at u l
    omega
  have q : ∀ x ∈ s, qw 7 p x ≤ 2 / 7 := by
    intro x hx
    have l : (sqs s x : ℝ) ≤ 144 := by exact_mod_cast low x hx
    have b := h.q_bound hm m4 hs hx (by push_cast; linarith)
    have := h.qw_nonneg hm m4 hx
    push_cast at b
    nlinarith
  have a := h.sum_sqs hm m4 hs
  have b := h.sum_qsqs hm m4 hs
  have c : ∑ x ∈ s, qw 7 p x * (sqs s x : ℝ) ≤ ∑ x ∈ s, 2 / 7 * (sqs s x : ℝ) := by
    refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (q x hx) ?_
    have : 0 ≤ sqs s x := sum_nonneg fun b _ => sq_nonneg _
    exact_mod_cast this
  rw [← mul_sum, a, b] at c
  norm_num at c

/-! ### Eighteen sites -/

/-- Six block sums of three signs each. -/
theorem six_sq {ι : Type*} (t : Finset ι) (ht : t.card = 6) (f : ι → ℤ)
    (hf : ∀ i ∈ t, f i ^ 2 = 1 ∨ f i ^ 2 = 9) (f0 : ∑ i ∈ t, f i = 0) :
    6 ≤ ∑ i ∈ t, f i ^ 2 ∧ ((∀ i ∈ t, f i ^ 2 = 9) ∨ ∑ i ∈ t, f i ^ 2 ≤ 38) := by
  classical
  have e : ∑ i ∈ t, f i ^ 2 = 54 - 8 * ((t.filter fun i => f i ^ 2 = 1).card : ℤ) := by
    have : ∀ i ∈ t, f i ^ 2 = 9 - 8 * (if f i ^ 2 = 1 then 1 else 0) := by
      intro i hi
      rcases hf i hi with h | h <;> rw [h] <;> norm_num
    rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, sum_const, ht, card_filter]
    push_cast; norm_num
  have le := card_filter_le t fun i => f i ^ 2 = 1
  rw [ht] at le
  refine ⟨by omega, ?_⟩
  rcases Nat.lt_or_ge (t.filter fun i => f i ^ 2 = 1).card 2 with c | c
  · left
    rcases Nat.lt_or_ge (t.filter fun i => f i ^ 2 = 1).card 1 with c1 | c1
    · have z := card_eq_zero.mp (Nat.lt_one_iff.mp c1)
      intro i hi
      refine (hf i hi).resolve_left fun h => ?_
      have : i ∈ t.filter fun i => f i ^ 2 = 1 := mem_filter.mpr ⟨hi, h⟩
      rw [z] at this; simp at this
    · obtain ⟨a, ha⟩ := card_eq_one.mp (le_antisymm (Nat.lt_succ_iff.mp c) c1)
      have a1 : a ∈ t.filter fun i => f i ^ 2 = 1 := by rw [ha]; exact mem_singleton_self a
      obtain ⟨at', a2⟩ := mem_filter.mp a1
      exfalso
      have d : (3 : ℤ) ∣ ∑ i ∈ t.erase a, f i := by
        refine dvd_sum fun i hi => ?_
        have : f i ^ 2 = 9 := (hf i (mem_of_mem_erase hi)).resolve_left fun h => by
          have : i ∈ t.filter fun i => f i ^ 2 = 1 := mem_filter.mpr ⟨mem_of_mem_erase hi, h⟩
          rw [ha, mem_singleton] at this
          exact ne_of_mem_erase hi this
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (this.trans (by norm_num : (9 : ℤ) = 3 ^ 2)) with h | h
          <;> rw [h] <;> norm_num
      rw [← add_sum_erase _ _ at'] at f0
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (a2.trans (one_pow 2).symm) with h | h <;> omega
  · right; omega

omit [Fintype V] in
/-- Three signs. -/
theorem three_signs {b : Finset V} (hb : b.card = 3) {x : V → ℤ}
    (hx : ∀ v, x v = 1 ∨ x v = -1) : bsum x b ^ 2 = 1 ∨ bsum x b ^ 2 = 9 := by
  obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := card_eq_three.mp hb
  rw [bsum, sum_insert (by simp [hij, hik]), sum_insert (by simp [hjk]), sum_singleton]
  rcases hx i with h1 | h1 <;> rcases hx j with h2 | h2 <;> rcases hx k with h3 | h3 <;>
    simp [h1, h2, h3]

omit [Fintype V] in
theorem three_prod {b : Finset V} (hb : b.card = 3) {x y : V → ℤ}
    (hx : ∀ v, x v = 1 ∨ x v = -1) (hy : ∀ v, y v = 1 ∨ y v = -1)
    (bx : bsum x b ^ 2 = 9) (yb : bsum y b ^ 2 = 9) : (3 : ℤ) ∣ ∑ i ∈ b, x i * y i := by
  obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := card_eq_three.mp hb
  rw [bsum, sum_insert (by simp [hij, hik]), sum_insert (by simp [hjk]), sum_singleton] at bx yb
  rw [sum_insert (by simp [hij, hik]), sum_insert (by simp [hjk]), sum_singleton]
  have ex : x i = x j ∧ x j = x k := by
    rcases hx i with h1 | h1 <;> rcases hx j with h2 | h2 <;> rcases hx k with h3 | h3 <;>
      simp [h1, h2, h3] at bx ⊢
  have ey : y i = y j ∧ y j = y k := by
    rcases hy i with h1 | h1 <;> rcases hy j with h2 | h2 <;> rcases hy k with h3 | h3 <;>
      simp [h1, h2, h3] at yb ⊢
  rw [ex.1, ex.2, ey.1, ey.2]
  exact ⟨x k * y k, by ring⟩

theorem IsPairLaw.not_eighteen (h : IsPairLaw s p) (hm : Fintype.card V = 4 * 4 + 2)
    (hs : s.card = 4 * 4 + 10) : False := by
  classical
  have m4 : 4 ≤ 4 := le_refl _
  have bc := h.blocks_card hm m4 hs
  have b3 : ∀ b ∈ blocks s, b.card = 3 := by
    intro b hb
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    exact h.bl_card hm m4 hs j
  have six := fun x hx => six_sq (blocks s) (by omega) (bsum x)
    (fun b hb => three_signs (b3 b hb) (h.sign x hx)) (h.bsum_total hm m4 hs hx)
  set H := s.filter fun x => ∀ b ∈ blocks s, bsum x b ^ 2 = 9 with hH
  have H54 : ∀ x ∈ H, sqs s x = 54 := by
    intro x hx
    rw [sqs, sum_congr rfl (mem_filter.mp hx).2, sum_const, (by omega : (blocks s).card = 6)]
    norm_num
  have q0 := fun x hx => h.qw_nonneg (x := x) hm m4 hx
  have a := h.sum_sqs hm m4 hs
  have b := h.sum_qsqs hm m4 hs
  have c := h.sum_q hm m4 hs
  -- the patterns outside `H`
  have out : ∑ x ∈ s.filter (fun x => ¬ ∀ b ∈ blocks s, bsum x b ^ 2 = 9),
        qw 4 p x * ((sqs s x : ℝ) - 6)
      ≤ ∑ x ∈ s.filter (fun x => ¬ ∀ b ∈ blocks s, bsum x b ^ 2 = 9),
        9 / 32 * ((sqs s x : ℝ) - 6) := by
    refine sum_le_sum fun x hx => ?_
    obtain ⟨xs, xn⟩ := mem_filter.mp hx
    have l1 : (6 : ℝ) ≤ sqs s x := by exact_mod_cast (six x xs).1
    have l2 : (sqs s x : ℝ) ≤ 38 := by exact_mod_cast (six x xs).2.resolve_left xn
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have b := h.q_bound hm m4 hs xs (by push_cast; linarith)
    have := q0 x xs
    push_cast at b
    nlinarith
  have t1 := sum_filter_add_sum_filter_not s (fun x => ∀ b ∈ blocks s, bsum x b ^ 2 = 9)
    (fun x => qw 4 p x * ((sqs s x : ℝ) - 6))
  have t2 := sum_filter_add_sum_filter_not s (fun x => ∀ b ∈ blocks s, bsum x b ^ 2 = 9)
    (fun x => 9 / 32 * ((sqs s x : ℝ) - 6))
  have u1 : ∑ x ∈ H, qw 4 p x * ((sqs s x : ℝ) - 6) = 48 * ∑ x ∈ H, qw 4 p x := by
    rw [mul_sum]
    exact sum_congr rfl fun x hx => by rw [H54 x hx]; push_cast; ring
  have u2 : ∑ x ∈ H, 9 / 32 * ((sqs s x : ℝ) - 6) = H.card * (27 / 2) := by
    rw [sum_congr rfl fun x hx => by rw [H54 x hx], sum_const, nsmul_eq_mul]; norm_num
  have w1 : ∑ x ∈ s, qw 4 p x * ((sqs s x : ℝ) - 6) = 174 := by
    simp only [mul_sub, sum_sub_distrib]
    rw [← sum_mul, b, c]; push_cast; norm_num
  have w2 : ∑ x ∈ s, 9 / 32 * ((sqs s x : ℝ) - 6) = 108 := by
    rw [← mul_sum, sum_sub_distrib, a, sum_const, hs]; push_cast; norm_num
  rw [w1] at t1
  rw [w2] at t2
  -- the patterns in `H`
  have inn : ∀ x ∈ H, 9 * qw 4 p x + ∑ y ∈ H, qw 4 p y ≤ 7 := by
    intro x hx
    obtain ⟨xs, xH⟩ := mem_filter.mp hx
    have f := h.form hm m4 hs (fun i => (x i : ℝ)) (by exact_mod_cast h.balanced (by omega) xs)
    have e1 : ∑ i, (x i : ℝ) ^ 2 = 18 := by
      have := self_product (h.sign x xs)
      rw [hm] at this
      simp only [pow_two]; exact_mod_cast this
    have e2 : ∑ i, (x i : ℝ) * ∑ j ∈ bl s i, (x j : ℝ) = 54 := by
      have := h.sqs_eq hm m4 hs x
      rw [H54 x hx] at this
      simp only [mul_sum]; exact_mod_cast this.symm
    rw [e1, e2] at f
    have g : ∑ y ∈ s, qw 4 p y * ((∑ i, (x i : ℝ) * (y i : ℝ)) ^ 2 - 4) = 224 := by
      simp only [mul_sub, sum_sub_distrib]
      rw [f, ← sum_mul, c]; push_cast; norm_num
    have dv : ∀ y ∈ s, (4 : ℤ) ∣ ∑ i, x i * y i + 18 := by
      intro y hy
      have := four_dvd (h.sign x xs) (h.sign y hy) (h.balanced (by omega) xs)
        (h.balanced (by omega) hy)
      rw [hm] at this; exact_mod_cast this
    have ge : ∀ r : ℤ, ∀ y ∈ s, 0 ≤ r → (r ≤ ∑ i, x i * y i ∨ ∑ i, x i * y i ≤ -r) →
        (r : ℝ) ^ 2 ≤ (∑ i, (x i : ℝ) * (y i : ℝ)) ^ 2 := by
      intro r y _ r0 hr
      have : r ^ 2 ≤ (∑ i, x i * y i) ^ 2 := by rcases hr with h | h <;> nlinarith
      exact_mod_cast this
    have g1 : ∀ y ∈ s, 0 ≤ qw 4 p y * ((∑ i, (x i : ℝ) * (y i : ℝ)) ^ 2 - 4) := by
      intro y hy
      refine mul_nonneg (q0 y hy) ?_
      have := ge 2 y hy (by norm_num) (by have := dv y hy; omega)
      push_cast at this; linarith
    have g2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ s : H ⊆ s)
      (f := fun y => qw 4 p y * ((∑ i, (x i : ℝ) * (y i : ℝ)) ^ 2 - 4)) fun y hy _ => g1 y hy
    rw [g] at g2
    have g3 : ∑ y ∈ H, (32 * qw 4 p y + if y = x then 288 * qw 4 p x else 0)
        ≤ ∑ y ∈ H, qw 4 p y * ((∑ i, (x i : ℝ) * (y i : ℝ)) ^ 2 - 4) := by
      refine sum_le_sum fun y hy => ?_
      obtain ⟨ys, yH⟩ := mem_filter.mp hy
      split_ifs with hyx
      · subst hyx
        have : ∑ i, (y i : ℝ) * (y i : ℝ) = 18 := by simpa only [pow_two] using e1
        rw [this]; linarith
      · have d3 : (3 : ℤ) ∣ ∑ i, x i * y i := by
          rw [← h.sum_blocks hm m4 hs]
          exact dvd_sum fun b hb =>
            three_prod (b3 b hb) (h.sign x xs) (h.sign y ys) (xH b hb) (yH b hb)
        have := ge 6 y ys (by norm_num) (by have := dv y ys; omega)
        have := q0 y ys
        push_cast at *; nlinarith
    rw [sum_add_distrib, ← mul_sum, sum_ite_eq', ite_eq_left hx] at g3
    linarith
  have fin := sum_le_sum inn
  rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at fin
  set σ := ∑ x ∈ H, qw 4 p x
  set k : ℝ := (H.card : ℝ)
  have k0 : 0 ≤ k := Nat.cast_nonneg _
  have l : 66 ≤ 48 * σ - 27 / 2 * k := by linarith
  nlinarith [sq_nonneg (2 * k - 11)]

/-! ### The theorem -/

/-- **Main theorem.** If `n ≡ 2 (mod 4)` and `n ≥ 18`, a law on sign patterns on `n` sites with all
pair correlations `-1 / (n - 1)` uses at least `n + 9` patterns. Fairness is not assumed. -/
theorem IsPairLaw.lower_nine (h : IsPairLaw s p) (h4 : Fintype.card V % 4 = 2)
    (h18 : 18 ≤ Fintype.card V) : Fintype.card V + 9 ≤ s.card := by
  by_contra hc
  have l := h.lower h4 (by omega)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Fintype.card V = 4 * m + 2 := ⟨Fintype.card V / 4, by omega⟩
  have hs : s.card = 4 * m + 10 := by omega
  rcases h.sites hm (by omega) hs with rfl | rfl
  · exact h.not_eighteen hm hs
  · exact h.not_thirty hm hs

/-- From a law on patterns to a law on classes `{x, -x}`. -/
theorem class_key (r : (V → ℤ) → (V → ℤ)) (hr : ∀ x, r x = x ∨ r x = -x)
    (f : (V → ℤ) → ℝ) (hf : ∀ x, f (-x) = f x) :
    ∑ y ∈ s.image r, (∑ x ∈ s.filter (fun x => r x = y), p x) * f y = ∑ x ∈ s, p x * f x := by
  rw [← sum_fiberwise_of_maps_to (s := s) (t := s.image r) (g := r)
    (fun x hx => mem_image_of_mem r hx)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [← (mem_filter.mp hx).2]
  rcases hr x with e | e <;> rw [e]
  rw [hf]

/-- The same for classes `{x, -x}`: if `t` contains `x` or `-x` for every used pattern `x`, then
`t` has at least `n + 9` elements. -/
theorem IsPairLaw.lower_nine_classes (h : IsPairLaw s p) (h4 : Fintype.card V % 4 = 2)
    (h18 : 18 ≤ Fintype.card V) (t : Finset (V → ℤ)) (ht : ∀ x ∈ s, x ∈ t ∨ -x ∈ t) :
    Fintype.card V + 9 ≤ t.card := by
  classical
  let r : (V → ℤ) → (V → ℤ) := fun x => if x ∈ t then x else -x
  have hr : ∀ x, r x = x ∨ r x = -x := fun x => by
    by_cases hx : x ∈ t <;> simp [r, hx]
  have key := class_key (s := s) (p := p) r hr
  have law : IsPairLaw (s.image r) (fun y => ∑ x ∈ s.filter (fun x => r x = y), p x) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact sum_pos (fun z hz => h.pos z (mem_filter.mp hz).1) ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
    · intro y hy v
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      rcases hr x with e | e <;> rcases h.sign x hx v with h1 | h1 <;> simp [e, h1]
    · have := key (fun _ => 1) (fun _ => rfl)
      simpa [h.total] using this
    · intro u v huv
      have := key (fun x => (x u : ℝ) * (x v : ℝ)) (fun x => by simp)
      rw [this, h.corr u v huv]
  refine (law.lower_nine h4 h18).trans (card_le_card ?_)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  by_cases hxt : x ∈ t
  · simp [r, hxt]
  · simpa [r, hxt] using (ht x hx).resolve_left hxt

/-- `S n ≥ n + 9` for `n ≡ 2 (mod 4)`, `n ≥ 18`, if some boundary law exists on `n` sites. -/
theorem S_lower_nine {n k : ℕ} (h : HasLaw (Fin n) k) (h4 : n % 4 = 2) (h18 : 18 ≤ n) :
    n + 9 ≤ S n := by
  obtain ⟨s, p, hp, hc⟩ : HasLaw (Fin n) (S n) := Nat.sInf_mem (s := {k | HasLaw (Fin n) k}) ⟨k, h⟩
  have := hp.isPairLaw.lower_nine (by simpa using h4) (by simpa using h18)
  rw [Fintype.card_fin] at this; omega

theorem S_eighteen' : 27 ≤ S 18 ∧ S 18 ≤ 30 :=
  ⟨S_lower_nine hasLaw_18 (by norm_num) (by norm_num), S_le hasLaw_18⟩
theorem S_twentytwo' : 31 ≤ S 22 ∧ S 22 ≤ 34 :=
  ⟨S_lower_nine hasLaw_22 (by norm_num) (by norm_num), S_le hasLaw_22⟩
theorem S_twentysix' : 35 ≤ S 26 ∧ S 26 ≤ 42 :=
  ⟨S_lower_nine hasLaw_26 (by norm_num) (by norm_num), S_le hasLaw_26⟩

end PVGEight
