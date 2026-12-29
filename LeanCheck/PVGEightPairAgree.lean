import LeanCheck.PVGEightPlusEight

/-!
# At least `n + 9` patterns when `4 ∣ n` and `n ≥ 16`

Let `n = 4 ν` with `ν ≥ 4`. Two sites `i`, `j` agree in at least `2 ν + 3` patterns.

Suppose that they agree in exactly `2 ν + 2` patterns. Give the pattern `x` the weight
`1 - p x / M`, where `M` is the largest possible probability. The patterns that agree at `i` and
`j` have the total weight `1 + 1 / ν`. For a third site `l`, those of them that separate `i` and
`l` have the weight `0` or `1`. The weight is `1` for exactly `2 ν + 2` sites. So every agreeing
pattern of positive weight has a weight of at most `1 / ν`, and it is constant on the other
`2 ν - 2` sites. The second moment of the sum over these sites gives `(ν - 1) ^ 2 ≤ ν + 1`, which
is false.

Counting the agreements with one site gives at least `n + 8` patterns. For exactly `n + 8`
patterns the number of agreements is even for two sites of the same parity class, and a site in
the larger class has too many agreements.

Main results:
* `IsBoundaryLaw.agree_five`: at least `n / 2 + 3` agreements;
* `IsBoundaryLaw.lower_nine_four`, `S_lower_nine_four`: at least `n + 9` patterns;
* the bounds for 16, 20, 24 and 28 sites.
-/

open Finset

namespace PVGEight

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s : Finset (V → ℤ)} {p : (V → ℤ) → ℝ}

/-- A balanced pattern separates a site from half of the sites. -/
theorem IsBoundaryLaw.sep_half (h : IsBoundaryLaw s p) {ν : ℕ} (hn : Fintype.card V = 4 * ν)
    (h1 : 1 ≤ ν) {x : V → ℤ} (hx : x ∈ s) (i : V) : ∑ l, sepBy i l x = 2 * ν := by
  have b := h.balanced (by omega) hx
  have e : ∀ l, sepBy i l x = 1 / 2 - (x i : ℝ) / 2 * x l := fun l => by
    rcases h.sign x hx i with a | a <;> rcases h.sign x hx l with c | c <;>
      norm_num [sepBy, a, c]
  have b' : ∑ l, (x l : ℝ) = 0 := by exact_mod_cast b
  simp only [e, sum_sub_distrib, ← mul_sum, b', sum_const, card_univ, hn, nsmul_eq_mul]
  push_cast; ring

/-- The second moment of the sum over a set of sites. -/
theorem IsBoundaryLaw.part_moment (h : IsBoundaryLaw s p) (hV : 2 ≤ Fintype.card V)
    (C : Finset V) : (∑ x ∈ s, p x * (∑ v ∈ C, (x v : ℝ)) ^ 2) * ((Fintype.card V : ℝ) - 1)
      = C.card * ((Fintype.card V : ℝ) - C.card) := by
  have hm : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  have m1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  have a : ∑ x ∈ s, p x * (∑ v ∈ C, (x v : ℝ)) ^ 2
      = ∑ u ∈ C, ∑ v ∈ C, ∑ x ∈ s, p x * ((x u : ℝ) * (x v : ℝ)) := by
    have : ∀ x ∈ s, p x * (∑ v ∈ C, (x v : ℝ)) ^ 2
        = ∑ u ∈ C, ∑ v ∈ C, p x * ((x u : ℝ) * (x v : ℝ)) := fun x _ => by
      rw [sq, sum_mul_sum, mul_sum]; exact sum_congr rfl fun u _ => by rw [mul_sum]
    rw [sum_congr rfl this, sum_comm]
    exact sum_congr rfl fun u _ => sum_comm
  have b : ∀ u ∈ C, ∑ v ∈ C, ∑ x ∈ s, p x * ((x u : ℝ) * (x v : ℝ))
      = 1 + ((C.card : ℝ) - 1) * (-1 / ((Fintype.card V : ℝ) - 1)) := fun u hu => by
    rw [← add_sum_erase _ _ hu]
    have c1 : ∑ x ∈ s, p x * ((x u : ℝ) * (x u : ℝ)) = 1 := by
      rw [← h.total]
      refine sum_congr rfl fun x hx => ?_
      rcases h.sign x hx u with e | e <;> simp [e]
    rw [c1, sum_congr rfl fun v hv => h.corr u v (mem_erase.mp hv).1.symm, sum_const,
      card_erase_of_mem hu, nsmul_eq_mul, Nat.cast_sub (card_pos.mpr ⟨u, hu⟩)]
    push_cast; ring
  rw [a, sum_congr rfl b, sum_const, nsmul_eq_mul]
  field_simp; ring

/-- **Two sites agree in at least `n / 2 + 3` patterns** if `4 ∣ n` and `n ≥ 16`. -/
theorem IsBoundaryLaw.agree_five (h : IsBoundaryLaw s p) {ν : ℕ} (hn : Fintype.card V = 4 * ν)
    (h4 : 4 ≤ ν) {i j : V} (hij : i ≠ j) : 2 * ν + 3 ≤ (agree s i j).card := by
  have low := h.agree_four hn (by omega) hij
  by_contra hc
  have cA : (agree s i j).card = 2 * ν + 2 := by omega
  have m4 : (4 : ℝ) ≤ ν := by exact_mod_cast h4
  have v0 : (ν : ℝ) ≠ 0 := by linarith
  have v1 : 4 * (ν : ℝ) - 1 ≠ 0 := by linarith
  have hn' : (Fintype.card V : ℝ) = 4 * ν := by rw [hn]; push_cast; ring
  set A := agree s i j with hA
  have sA : ∀ {x}, x ∈ A → x ∈ s ∧ x i = x j := fun hx => mem_filter.mp hx
  have dn : ∀ x ∈ A, 0 ≤ dev V p x := fun x hx => h.dev_nonneg ⟨ν, hn⟩ (by omega) (sA hx).1
  -- the total weight
  have tot : ∑ x ∈ A, dev V p x = 1 + 1 / (ν : ℝ) := by
    have a := h.isPairLaw.mass_agree (by omega) hij
    rw [← hA, hn'] at a
    simp only [dev, sum_sub_distrib, ← sum_div, ← sum_mul, sum_const, nsmul_eq_mul, mul_one]
    rw [cA, hn']; push_cast
    field_simp
    linear_combination -(1 / 2 : ℝ) * a
  -- the weight of the patterns that separate a third site
  have wt : ∀ l, ∃ z : ℤ, ∑ x ∈ A, dev V p x * sepBy i l x = z := fun l => by
    refine ⟨(#(A.filter fun x => x i ≠ x l) : ℤ) - (if l = i ∨ l = j then 0 else (ν + 1 : ℤ)), ?_⟩
    by_cases hl : l = i ∨ l = j
    · have e : ∀ x ∈ A, x i = x l := fun x hx => by
        rcases hl with rfl | rfl
        · rfl
        · exact (sA hx).2
      rw [ite_eq_left hl, filter_false_of_mem fun x hx => not_not.mpr (e x hx)]
      simp only [card_empty, Nat.cast_zero, sub_zero, Int.cast_zero]
      exact sum_eq_zero fun x hx => by rw [sepBy_eq_zero.mpr (e x hx), mul_zero]
    · rw [ite_eq_right hl]; push Not at hl
      have hil : i ≠ l := hl.1.symm
      have hjl : j ≠ l := hl.2.symm
      have cut : ∀ f : (V → ℤ) → ℝ, 2 * ∑ x ∈ A, f x * sepBy i l x
          = ∑ x ∈ s, f x * sepBy i l x + ∑ x ∈ s, f x * sepBy j l x
            - ∑ x ∈ s, f x * sepBy i j x := by
        intro f
        rw [hA, agree, sum_filter, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun x hx => ?_
        rcases h.sign x hx i with a | a <;> rcases h.sign x hx j with b | b <;>
          rcases h.sign x hx l with c | c <;> norm_num [sepBy, a, b, c] <;> ring
      have cnt : ∀ u w : V, ∑ x ∈ s, (1 : ℝ) * sepBy u w x
          = #(s.filter fun x => x u ≠ x w) := fun u w => by
        rw [card_filter]; push_cast
        refine sum_congr rfl fun x _ => ?_
        unfold sepBy; by_cases q : x u = x w <;> simp [q]
      have cntA : ∑ x ∈ A, (1 : ℝ) * sepBy i l x = #(A.filter fun x => x i ≠ x l) := by
        rw [card_filter]; push_cast
        refine sum_congr rfl fun x _ => ?_
        unfold sepBy; by_cases q : x i = x l <;> simp [q]
      have a1 := cut (dev V p)
      have a2 := cut fun _ => 1
      rw [h.dev_sep hn (by omega), h.dev_sep hn (by omega), h.dev_sep hn (by omega), gap, gap, gap,
        Nat.cast_sub (h.separate hn (by omega) hil).1,
        Nat.cast_sub (h.separate hn (by omega) hjl).1,
        Nat.cast_sub (h.separate hn (by omega) hij).1] at a1
      rw [cnt, cnt, cnt, cntA] at a2
      push_cast at a1 a2 ⊢
      linarith
  have wle : ∀ l, ∑ x ∈ A, dev V p x * sepBy i l x ≤ 1 + 1 / (ν : ℝ) := fun l => by
    rw [← tot]
    exact sum_le_sum fun x hx => mul_le_of_le_one_right (dn x hx) (sepBy_le i l x)
  have wnn : ∀ l, 0 ≤ ∑ x ∈ A, dev V p x * sepBy i l x := fun l =>
    sum_nonneg fun x hx => mul_nonneg (dn x hx) (sepBy_nonneg i l x)
  have inv : 1 / (ν : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have w01 : ∀ l, ∑ x ∈ A, dev V p x * sepBy i l x = 0 ∨
      ∑ x ∈ A, dev V p x * sepBy i l x = 1 := fun l => by
    obtain ⟨z, hz⟩ := wt l
    have a := wle l; have b := wnn l
    rw [hz] at a b ⊢
    have a' : z < 2 := by exact_mod_cast (by linarith : (z : ℝ) < 2)
    have b' : 0 ≤ z := by exact_mod_cast b
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> simp
  -- the sites with weight one
  set L : Finset V := univ.filter fun l => ∑ x ∈ A, dev V p x * sepBy i l x = 1 with hL
  have cL : L.card = 2 * ν + 2 := by
    have a : ∑ l, ∑ x ∈ A, dev V p x * sepBy i l x = L.card := by
      rw [hL, card_filter]; push_cast
      refine sum_congr rfl fun l _ => ?_
      rcases w01 l with e | e <;> simp [e]
    rw [sum_comm] at a
    have b : ∀ x ∈ A, ∑ l, dev V p x * sepBy i l x = dev V p x * (2 * ν) := fun x hx => by
      rw [← mul_sum, h.sep_half hn (by omega) (sA hx).1]
    rw [sum_congr rfl b, ← sum_mul, tot] at a
    have : (L.card : ℝ) = ((2 * ν + 2 : ℕ) : ℝ) := by rw [← a]; push_cast; field_simp
    exact_mod_cast this
  -- a pattern of positive weight is constant on the other sites
  have con : ∀ x ∈ A, 0 < dev V p x → ∀ l ∈ Lᶜ, x l = x i := fun x hx hd l hl => by
    have e : ∑ x ∈ A, dev V p x * sepBy i l x = 0 := (w01 l).resolve_right fun q =>
      (mem_compl.mp hl) (mem_filter.mpr ⟨mem_univ l, q⟩)
    have := (sum_eq_zero_iff_of_nonneg fun y hy =>
      mul_nonneg (dn y hy) (sepBy_nonneg i l y)).mp e x hx
    exact (sepBy_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hd.ne')).symm
  -- its weight is at most `1 / ν`
  have small : ∀ x ∈ A, dev V p x ≤ 1 / (ν : ℝ) := fun x hx => by
    rcases (dn x hx).eq_or_lt with e | hd
    · rw [← e]; positivity
    obtain ⟨l, hl, hs⟩ : ∃ l ∈ L, sepBy i l x = 0 := by
      by_contra q; push Not at q
      have a := h.sep_half hn (by omega) (sA hx).1 i
      have b : ∑ l ∈ L, sepBy i l x = L.card := by
        rw [card_eq_sum_ones]; push_cast
        exact sum_congr rfl fun l hl => (sepBy_or i l x).resolve_left (q l hl)
      have c := sum_le_univ_sum_of_nonneg (s := L) fun l => sepBy_nonneg i l x
      rw [a, b, cL] at c; push_cast at c; linarith
    have a := (mem_filter.mp hl).2
    have b : dev V p x ≤ ∑ y ∈ A, (dev V p y - dev V p y * sepBy i l y) := by
      refine le_trans (le_of_eq (by rw [hs]; ring)) (single_le_sum
        (f := fun y => dev V p y - dev V p y * sepBy i l y) (fun y hy => ?_) hx)
      exact sub_nonneg.mpr (mul_le_of_le_one_right (dn y hy) (sepBy_le i l y))
    rw [sum_sub_distrib, tot, a] at b; linarith
  -- the second moment of the sum over these sites
  have cC : ((Lᶜ).card : ℝ) = 2 * ν - 2 := by
    rw [card_compl, hn, cL, Nat.cast_sub (by omega)]; push_cast; ring
  have mom := h.part_moment (by omega) Lᶜ
  rw [cC, hn'] at mom
  have pt : ∀ x ∈ A, ((ν : ℝ) - 1) * dev V p x * (2 * ν - 2) ^ 2 * ν
      ≤ p x * (∑ v ∈ Lᶜ, (x v : ℝ)) ^ 2 * ((4 * ν - 1) * (ν + 1)) := fun x hx => by
    have pp := h.pos x (sA hx).1
    rcases (dn x hx).eq_or_lt with e | hd
    · rw [← e]
      have : (0 : ℝ) ≤ 4 * ν - 1 := by linarith
      simp only [mul_zero, zero_mul]; positivity
    have e : (∑ v ∈ Lᶜ, (x v : ℝ)) ^ 2 = (2 * ν - 2) ^ 2 := by
      rw [sum_congr rfl fun v hv => by rw [con x hx hd v hv], sum_const, nsmul_eq_mul, cC, mul_pow]
      rcases h.sign x (sA hx).1 i with q | q <;> simp [q]
    have d : dev V p x * ν = ν - p x * ((4 * ν - 1) * (ν + 1)) := by
      rw [dev, hn']; field_simp
    have b := small x hx
    rw [le_div_iff₀ (by linarith)] at b
    rw [e]
    have : ((ν : ℝ) - 1) * dev V p x * ν ≤ p x * ((4 * ν - 1) * (ν + 1)) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (2 * (ν : ℝ) - 2))]
  have fin1 := sum_le_sum pt
  rw [← sum_mul, ← sum_mul, ← sum_mul, ← mul_sum, tot] at fin1
  have fin2 : ∑ x ∈ A, p x * (∑ v ∈ Lᶜ, (x v : ℝ)) ^ 2
      ≤ ∑ x ∈ s, p x * (∑ v ∈ Lᶜ, (x v : ℝ)) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ =>
      mul_nonneg (h.pos x hx).le (sq_nonneg _)
  have fin3 := mul_le_mul_of_nonneg_right fin2
    (by nlinarith : (0 : ℝ) ≤ (4 * ν - 1) * (ν + 1))
  have e1 : ((ν : ℝ) - 1) * (1 + 1 / ν) * (2 * ν - 2) ^ 2 * ν
      = (ν - 1) * (ν + 1) * (2 * ν - 2) ^ 2 := by field_simp
  rw [e1] at fin1
  have e2 : (ν - 1) * (ν + 1) * (2 * ν - 2) ^ 2
      ≤ (2 * (ν : ℝ) - 2) * (4 * ν - (2 * ν - 2)) * (ν + 1) := by
    rw [← mom]; linarith
  have pos1 : 0 < ((ν : ℝ) - 1) * (ν + 1) := by nlinarith
  have e3 : (ν - 1) * (ν + 1) * (4 * ((ν : ℝ) - 1) ^ 2) ≤ (ν - 1) * (ν + 1) * (4 * (ν + 1)) := by
    nlinarith
  have := le_of_mul_le_mul_left e3 pos1
  nlinarith

/-- There is no law with exactly `n + 8` patterns if `4 ∣ n` and `n ≥ 16`. -/
theorem IsBoundaryLaw.not_eight (h : IsBoundaryLaw s p) {ν : ℕ} (hn : Fintype.card V = 4 * ν)
    (h4 : 4 ≤ ν) : s.card ≠ 4 * ν + 8 := by
  intro hs
  have low : ∀ i j : V, i ≠ j → -2 ≤ gram s i j := fun i j hij => by
    have := h.agree_five hn h4 hij
    have := h.isPairLaw.gram_agree i j
    omega
  have two : ∀ i j : V, (2 : ℤ) ∣ gram s i j := fun i j => by
    have := h.isPairLaw.gram_agree i j
    omega
  -- a class with at least half of the sites is impossible
  have key : ∀ i : V, (univ.filter fun j => (4 : ℤ) ∣ gram s i j).card < 2 * ν := by
    intro i
    by_contra hc
    set B := univ.filter fun j => (4 : ℤ) ∣ gram s i j with hB
    have iB : i ∈ B := by
      rw [hB, mem_filter, h.isPairLaw.gram_self, hs]
      exact ⟨mem_univ i, ⟨(ν : ℤ) + 2, by push_cast; ring⟩⟩
    have a := h.gram_rest (by omega) i
    have b : ∑ j ∈ univ.erase i, ((if j ∈ B then 2 else 0) + (-2 : ℤ))
        ≤ ∑ j ∈ univ.erase i, gram s i j := by
      refine sum_le_sum fun j hj => ?_
      have l := low i j (mem_erase.mp hj).1.symm
      by_cases q : j ∈ B
      · have := (mem_filter.mp q).2
        rw [ite_eq_left q]; omega
      · rw [ite_eq_right q]; omega
    have c : (univ.erase i).filter (fun j => j ∈ B) = B.erase i := by
      ext j; simp [and_comm]
    rw [a, sum_add_distrib, ← sum_filter, c, sum_const, sum_const, card_erase_of_mem iB,
      card_erase_of_mem (mem_univ i), card_univ, hn, hs, nsmul_eq_mul, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at b
    push_cast at b
    omega
  obtain ⟨i⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set B := univ.filter fun j => (4 : ℤ) ∣ gram s i j with hB
  have ki := key i
  rw [← hB] at ki
  have co : B.card + Bᶜ.card = 4 * ν := by rw [card_add_card_compl, hn]
  obtain ⟨k, hk⟩ : (Bᶜ).Nonempty := card_pos.mp (by omega)
  have out : ∀ j ∈ Bᶜ, ¬ (4 : ℤ) ∣ gram s i j := fun j hj q =>
    (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ j, q⟩)
  have sub : Bᶜ ⊆ univ.filter fun j => (4 : ℤ) ∣ gram s k j := fun j hj => by
    refine mem_filter.mpr ⟨mem_univ j, ?_⟩
    have a := h.isPairLaw.gram_triple i k j
    have b := out k hk; have c := out j hj
    have d := two i k; have e := two i j
    rw [hs] at a; push_cast at a
    omega
  have := card_le_card sub
  have := key k
  omega

/-- **At least `n + 9` patterns** if `4 ∣ n` and `n ≥ 16`. -/
theorem IsBoundaryLaw.lower_nine_four (h : IsBoundaryLaw s p) (h4 : 4 ∣ Fintype.card V)
    (h16 : 16 ≤ Fintype.card V) : Fintype.card V + 9 ≤ s.card := by
  have a := h.lower_eight h4 h16
  obtain ⟨ν, hn⟩ := h4
  have := h.not_eight hn (by omega)
  omega

theorem S_lower_nine_four {n k : ℕ} (h : HasLaw (Fin n) k) (h4 : 4 ∣ n) (h16 : 16 ≤ n) :
    n + 9 ≤ S n := by
  obtain ⟨s, p, hp, hc⟩ : HasLaw (Fin n) (S n) := Nat.sInf_mem (s := {k | HasLaw (Fin n) k}) ⟨k, h⟩
  have := hp.lower_nine_four (by simpa using h4) (by simpa using h16)
  rw [Fintype.card_fin] at this; omega

theorem S_sixteen_nine : 25 ≤ S 16 ∧ S 16 ≤ 26 :=
  ⟨S_lower_nine_four hasLaw_16 (by norm_num) (by norm_num), S_le hasLaw_16⟩
theorem S_twenty_nine : 29 ≤ S 20 ∧ S 20 ≤ 30 :=
  ⟨S_lower_nine_four hasLaw_20 (by norm_num) (by norm_num), S_le hasLaw_20⟩
theorem S_twentyfour_nine : 33 ≤ S 24 ∧ S 24 ≤ 34 :=
  ⟨S_lower_nine_four hasLaw_24 (by norm_num) (by norm_num), S_le hasLaw_24⟩
theorem S_twentyeight_nine : 37 ≤ S 28 ∧ S 28 ≤ 38 :=
  ⟨S_lower_nine_four hasLaw_28 (by norm_num) (by norm_num), S_le hasLaw_28⟩

end PVGEight
