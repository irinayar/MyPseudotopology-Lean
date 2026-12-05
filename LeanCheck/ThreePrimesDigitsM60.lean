import Mathlib.Data.Int.CardIntervalMod
import LeanCheck.ThreePrimesSegmentsM56

/-!
# ThreePrimesDigitsM60: forced digits, and the last block of a ball

* `block_dist`: for an interval of `h = A q + b` multiples `c + σ v` with `σ` a unit modulo `q`,
  the `ℓ¹` distance of the counts from `h / q` is `2 b (q - b) / q`.
* `blocks`: a uniform integer with `m` base-`p` digits, some of them fixed arbitrarily, and any
  disjoint intervals `[h i, h i + t i)` of free places: the residues modulo `q` prime to `p` are
  within the product of `2 b (q - b) / (q p^(t i))` of uniform, `b = p^(t i) % q`.
* `blocks_count`: consequently within `q^(F+1) p^(-(m-F))` when `F` places are fixed.
* `many_forced`: `p` odd, at most `L N` of `N^2` places fixed, `N ≥ 8 L`, `2^s ≤ p^(N/(2L))`.
* `last_block_card`, `last_block_cond`, `last_block_avg`: the last block of the ball of one base,
  conditionally on the lower part.
No `sorry`, no new axiom.
-/

namespace ThreePrimesDigitsM60

open Finset Real ThreePrimesAllBlocksM54 ThreePrimesAllModuliM55 ThreePrimesSegmentsM56
open scoped Classical

noncomputable def avgR (F : Finset ℕ) (f : ℕ → ℝ) : ℝ := (∑ x ∈ F, f x) / F.card

/-! ### Laws on `ZMod q` -/

variable {q : ℕ} [NeZero q]

noncomputable def d1 (μ : ZMod q → ℝ) : ℝ := ∑ a : ZMod q, |μ a - 1 / q|

lemma d1_nonneg (μ : ZMod q → ℝ) : 0 ≤ d1 μ := sum_nonneg (fun _ _ => abs_nonneg _)

noncomputable def conv (μ ν : ZMod q → ℝ) (a : ZMod q) : ℝ := ∑ b : ZMod q, μ b * ν (a - b)

lemma sum_sub_left (f : ZMod q → ℝ) (a : ZMod q) : ∑ b : ZMod q, f (a - b) = ∑ b : ZMod q, f b :=
  Equiv.sum_comp (Equiv.subLeft a) f

lemma sum_sub_right (f : ZMod q → ℝ) (b : ZMod q) : ∑ a : ZMod q, f (a - b) = ∑ a : ZMod q, f a :=
  Equiv.sum_comp (Equiv.subRight b) f

lemma conv_sub_uniform (μ ν : ZMod q → ℝ) (hμ : ∑ a, μ a = 1) (hν : ∑ a, ν a = 1) (a : ZMod q) :
    conv μ ν a - 1 / q = ∑ b : ZMod q, (μ b - 1 / q) * (ν (a - b) - 1 / q) := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h1 : ∀ b : ZMod q, (μ b - 1 / q) * (ν (a - b) - 1 / q)
      = μ b * ν (a - b) - (1 / q) * μ b - (1 / q) * ν (a - b) + (1 / q) * (1 / q) := by
    intro b
    ring
  rw [sum_congr rfl (fun b _ => h1 b), sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum, sum_sub_left, hμ, hν, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  unfold conv
  field_simp
  ring

lemma d1_conv_le (μ ν : ZMod q → ℝ) (hμ : ∑ a, μ a = 1) (hν : ∑ a, ν a = 1) :
    d1 (conv μ ν) ≤ d1 μ * d1 ν := by
  unfold d1
  have h1 : ∀ a : ZMod q, |conv μ ν a - 1 / q|
      ≤ ∑ b : ZMod q, |μ b - 1 / q| * |ν (a - b) - 1 / q| := by
    intro a
    rw [conv_sub_uniform μ ν hμ hν]
    refine le_trans (abs_sum_le_sum_abs _ _) (le_of_eq (sum_congr rfl (fun b _ => abs_mul _ _)))
  refine le_trans (sum_le_sum (fun a _ => h1 a)) (le_of_eq ?_)
  rw [sum_comm, sum_mul]
  refine sum_congr rfl (fun b _ => ?_)
  rw [← mul_sum, sum_sub_right (fun c => |ν c - 1 / q|)]

lemma d1_conv_le_left (μ ν : ZMod q → ℝ) (hν0 : ∀ a, 0 ≤ ν a) (hν : ∑ a, ν a = 1) :
    d1 (conv μ ν) ≤ d1 μ := by
  unfold d1
  have h1 : ∀ a : ZMod q, conv μ ν a - 1 / q = ∑ c : ZMod q, ν c * (μ (a - c) - 1 / q) := by
    intro a
    have h2 : conv μ ν a = ∑ c : ZMod q, ν c * μ (a - c) := by
      unfold conv
      refine (Equiv.sum_comp (Equiv.subLeft a) (fun b => μ b * ν (a - b))).symm.trans
        (sum_congr rfl (fun c _ => ?_))
      simp only [Equiv.subLeft_apply]
      rw [mul_comm, sub_sub_cancel]
    rw [h2, sum_congr rfl (fun c _ => mul_sub (ν c) (μ (a - c)) (1 / (q : ℝ))), sum_sub_distrib,
      ← sum_mul, hν, one_mul]
  have h3 : ∀ a : ZMod q, |conv μ ν a - 1 / q| ≤ ∑ c : ZMod q, ν c * |μ (a - c) - 1 / q| := by
    intro a
    rw [h1]
    refine le_trans (abs_sum_le_sum_abs _ _) (le_of_eq (sum_congr rfl (fun c _ => ?_)))
    rw [abs_mul, abs_of_nonneg (hν0 c)]
  refine le_trans (sum_le_sum (fun a _ => h3 a)) (le_of_eq ?_)
  rw [sum_comm]
  have h4 : ∀ c : ZMod q, ∑ a : ZMod q, ν c * |μ (a - c) - 1 / q|
      = ν c * ∑ a : ZMod q, |μ a - 1 / q| := by
    intro c
    rw [← mul_sum, sum_sub_right (fun b => |μ b - 1 / q|)]
  rw [sum_congr rfl (fun c _ => h4 c), ← sum_mul, hν, one_mul]

/-! ### One block -/

lemma card_mod_class (h : ℕ) (a : ZMod q) :
    ((range h).filter (fun v : ℕ => (v : ZMod q) = a)).card
      = h / q + if a.val < h % q then 1 else 0 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have h1 : (range h).filter (fun v : ℕ => (v : ZMod q) = a)
      = (range h).filter (fun v => v ≡ a.val [MOD q]) := by
    refine filter_congr (fun v _ => ?_)
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  rw [h1, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card h hq,
    Nat.mod_eq_of_lt (ZMod.val_lt a)]

lemma card_val_lt (b : ℕ) (hb : b ≤ q) : (univ.filter (fun a : ZMod q => a.val < b)).card = b := by
  have h1 : (univ.filter (fun a : ZMod q => a.val < b)).card = (range b).card := by
    refine card_bij (fun a _ => a.val) (fun a ha => mem_range.mpr (mem_filter.mp ha).2)
      (fun a _ a' _ h => ZMod.val_injective q h) (fun v hv => ?_)
    rw [mem_range] at hv
    have hvq : v < q := lt_of_lt_of_le hv hb
    refine ⟨(v : ZMod q), mem_filter.mpr ⟨mem_univ _, ?_⟩, ZMod.val_cast_of_lt hvq⟩
    rw [ZMod.val_cast_of_lt hvq]
    exact hv
  rw [h1, card_range]

/-- the exact distance for an interval -/
lemma interval_exact (h : ℕ) :
    ∑ a : ZMod q, |(((range h).filter (fun v : ℕ => (v : ZMod q) = a)).card : ℝ) - h / q|
      = 2 * ((h % q : ℕ) : ℝ) * (q - (h % q : ℕ)) / q := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  set A := h / q with hA
  set b := h % q with hb
  have hbq : b < q := Nat.mod_lt _ hq
  have hh : (h : ℝ) = (q : ℝ) * A + b := by exact_mod_cast (Nat.div_add_mod h q).symm
  have hhq : (h : ℝ) / q = A + b / q := by
    rw [hh]
    field_simp
  have hbr : (b : ℝ) / q ≤ 1 := by
    rw [div_le_one hqr]
    exact_mod_cast hbq.le
  have hb0 : (0 : ℝ) ≤ (b : ℝ) / q := by positivity
  have h1 : ∀ a : ZMod q,
      |(((range h).filter (fun v : ℕ => (v : ZMod q) = a)).card : ℝ) - h / q|
        = if a.val < b then 1 - (b : ℝ) / q else (b : ℝ) / q := by
    intro a
    rw [card_mod_class, ← hA, ← hb, hhq]
    split_ifs with hc
    · push_cast
      rw [show (A : ℝ) + 1 - (A + b / q) = 1 - b / q by ring, abs_of_nonneg (by linarith)]
    · push_cast
      rw [show (A : ℝ) + 0 - (A + b / q) = -(b / q) by ring, abs_neg, abs_of_nonneg hb0]
  rw [sum_congr rfl (fun a _ => h1 a), sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_val_lt b hbq.le]
  have h2 : ((univ.filter (fun a : ZMod q => ¬a.val < b)).card : ℝ) = (q : ℝ) - b := by
    have h3 := card_filter_add_card_filter_not (s := (univ : Finset (ZMod q)))
      (fun a : ZMod q => a.val < b)
    rw [card_val_lt b hbq.le, card_univ, ZMod.card] at h3
    have h4 : (b : ℝ) + ((univ.filter (fun a : ZMod q => ¬a.val < b)).card : ℝ) = q := by
      exact_mod_cast h3
    linarith
  rw [h2]
  field_simp
  ring

/-- the same for the translates of a unit multiple -/
lemma block_dist (σ c : ZMod q) (hσ : IsUnit σ) (h : ℕ) :
    ∑ a : ZMod q, |(((range h).filter (fun v : ℕ => c + σ * (v : ZMod q) = a)).card : ℝ) - h / q|
      = 2 * ((h % q : ℕ) : ℝ) * (q - (h % q : ℕ)) / q := by
  obtain ⟨w, hw⟩ := hσ
  set φ : ZMod q ≃ ZMod q := (Units.mulLeft w).trans (Equiv.addLeft c) with hφ
  rw [← interval_exact (q := q) h]
  refine (Equiv.sum_comp φ (fun a =>
    |(((range h).filter (fun v : ℕ => c + σ * (v : ZMod q) = a)).card : ℝ) - h / q|)).symm.trans
    (sum_congr rfl (fun a _ => ?_))
  congr 3
  refine congrArg card (filter_congr (fun v _ => ?_))
  have : φ a = c + σ * a := by
    simp [hφ, hw]
  rw [this]
  constructor
  · intro h1
    have h2 : σ * (v : ZMod q) = σ * a := add_left_cancel h1
    rw [← hw] at h2
    exact (Units.mul_right_inj w).mp h2
  · intro h1
    rw [h1]

lemma block_le (h : ℕ) : 2 * ((h % q : ℕ) : ℝ) * (q - (h % q : ℕ)) / q ≤ q / 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [div_le_div_iff₀ hq two_pos]
  nlinarith [sq_nonneg ((q : ℝ) - 2 * ((h % q : ℕ) : ℝ))]

/-! ### Integers with fixed digits -/

noncomputable def digitSet (p m : ℕ) (S : Finset ℕ) (δ : ℕ → ℕ) : Finset ℕ :=
  (range (p ^ m)).filter (fun x => ∀ k ∈ S, x / p ^ k % p = δ k)

noncomputable def law (F : Finset ℕ) (σ : ℕ) (a : ZMod q) : ℝ :=
  ((F.filter (fun x : ℕ => (σ : ZMod q) * (x : ZMod q) = a)).card : ℝ) / F.card

omit [NeZero q] in
lemma law_nonneg (F : Finset ℕ) (σ : ℕ) (a : ZMod q) : 0 ≤ law F σ a := by
  unfold law
  positivity

lemma sum_law (F : Finset ℕ) (σ : ℕ) (hF : F.Nonempty) : ∑ a : ZMod q, law F σ a = 1 := by
  have hc : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF.card_pos.ne'
  unfold law
  rw [← sum_div, div_eq_one_iff_eq hc]
  exact_mod_cast (card_eq_sum_card_fiberwise
    (f := fun x : ℕ => (σ : ZMod q) * (x : ZMod q)) (s := F) (t := univ)
    (fun _ _ => mem_univ _)).symm

/-- a sum of two independent parts has the convolution as its law -/
lemma law_sum (F G : Finset ℕ) (σ : ℕ) (X : Finset ℕ) (w : ℕ)
    (hX : X = (F ×ˢ G).image (fun fg => fg.1 + w * fg.2))
    (hinj : Set.InjOn (fun fg : ℕ × ℕ => fg.1 + w * fg.2) (F ×ˢ G : Finset (ℕ × ℕ))) :
    law (q := q) X σ = conv (law F σ) (law G (σ * w)) := by
  funext a
  unfold conv law
  have hcard : X.card = F.card * G.card := by
    rw [hX, card_image_of_injOn hinj, card_product]
  have hnum : ((X.filter (fun x : ℕ => (σ : ZMod q) * (x : ZMod q) = a)).card : ℝ)
      = ∑ b : ZMod q, ((F.filter (fun x : ℕ => (σ : ZMod q) * (x : ZMod q) = b)).card : ℝ)
          * ((G.filter (fun x : ℕ => ((σ * w : ℕ) : ZMod q) * (x : ZMod q) = a - b)).card : ℝ) := by
    have h1 : (X.filter (fun x : ℕ => (σ : ZMod q) * (x : ZMod q) = a)).card
        = ∑ f ∈ F, (G.filter (fun g : ℕ => ((σ * w : ℕ) : ZMod q) * (g : ZMod q)
            = a - (σ : ZMod q) * (f : ZMod q))).card := by
      rw [hX, filter_image,
        card_image_of_injOn (hinj.mono (coe_subset.mpr (filter_subset _ _))), card_filter,
        sum_product]
      refine sum_congr rfl (fun f _ => ?_)
      rw [← card_filter]
      refine congrArg card (filter_congr (fun g _ => ?_))
      push_cast
      constructor
      · intro h
        rw [← h]
        ring
      · intro h
        rw [mul_add, show (σ : ZMod q) * ((w : ZMod q) * g) = σ * w * g by ring, h]
        ring
    have h2 := sum_fiberwise F (fun f : ℕ => (σ : ZMod q) * (f : ZMod q))
      (fun f => ((G.filter (fun g : ℕ => ((σ * w : ℕ) : ZMod q) * (g : ZMod q)
        = a - (σ : ZMod q) * (f : ZMod q))).card : ℝ))
    rw [h1]
    push_cast at h2 ⊢
    rw [← h2]
    refine sum_congr rfl (fun b _ => ?_)
    rw [sum_congr rfl (fun f hf => by rw [(mem_filter.mp hf).2]), sum_const, nsmul_eq_mul]
  rw [hnum, hcard, sum_div]
  refine sum_congr rfl (fun b _ => ?_)
  push_cast
  rw [div_mul_div_comm]

lemma digit_low (p y w h k : ℕ) (hp : 0 < p) (hk : k < h) :
    (y + p ^ h * w) / p ^ k % p = y / p ^ k % p := by
  have h1 : p ^ h * w = p ^ k * (p * (p ^ (h - k - 1) * w)) := by
    rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add]
    congr 2
    omega
  rw [h1, Nat.add_mul_div_left _ _ (pow_pos hp k), Nat.add_mul_mod_self_left]

lemma digit_high (p low v high h t k : ℕ) (hp : 0 < p) (hlow : low < p ^ h) (hv : v < p ^ t)
    (hk : h + t ≤ k) :
    (low + p ^ h * v + p ^ (h + t) * high) / p ^ k = high / p ^ (k - (h + t)) := by
  have h1 : low + p ^ h * v < p ^ (h + t) := by
    rw [pow_add]
    exact digit_lt hlow hv
  have h2 : p ^ k = p ^ (h + t) * p ^ (k - (h + t)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h2, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (pow_pos hp _),
    Nat.div_eq_of_lt h1, zero_add]

lemma digit_block_zero (p low high h t k : ℕ) (hp : 0 < p) (hlow : low < p ^ h) (hk : h ≤ k)
    (hk' : k < h + t) : (low + p ^ (h + t) * high) / p ^ k % p = 0 := by
  have h1 : p ^ (h + t) * high = p ^ k * (p * (p ^ (h + t - k - 1) * high)) := by
    rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add]
    congr 2
    omega
  have h2 : low < p ^ k := lt_of_lt_of_le hlow (Nat.pow_le_pow_right hp hk)
  rw [h1, Nat.add_mul_div_left _ _ (pow_pos hp k), Nat.div_eq_of_lt h2, zero_add,
    Nat.mul_mod_right]

/-- the places of the interval `[h, h + t)` -/
def places (h t : ℕ) : Finset ℕ := Ico h (h + t)

lemma split_block (p m h t : ℕ) (S : Finset ℕ) (δ : ℕ → ℕ) (hp : 0 < p) (hm : h + t ≤ m)
    (hfree : Disjoint S (places h t)) :
    digitSet p m S δ
        = ((digitSet p m (S ∪ places h t) (fun k => if k ∈ S then δ k else 0)) ×ˢ range (p ^ t)).image
            (fun fg => fg.1 + p ^ h * fg.2)
      ∧ Set.InjOn (fun fg : ℕ × ℕ => fg.1 + p ^ h * fg.2)
          ((digitSet p m (S ∪ places h t) (fun k => if k ∈ S then δ k else 0)) ×ˢ range (p ^ t)
            : Finset (ℕ × ℕ)) := by
  set S' := S ∪ places h t with hS'
  set δ' : ℕ → ℕ := fun k => if k ∈ S then δ k else 0 with hδ'
  -- the decomposition of a number
  have hdec : ∀ x : ℕ, x = x % p ^ h + p ^ h * (x / p ^ h % p ^ t) + p ^ (h + t) * (x / p ^ (h + t)) := by
    intro x
    have h1 := Nat.mod_add_div x (p ^ h)
    have h2 := Nat.mod_add_div (x / p ^ h) (p ^ t)
    rw [Nat.div_div_eq_div_mul, ← pow_add] at h2
    conv_lhs => rw [← h1, ← h2]
    rw [pow_add]
    ring
  -- the block of a member of the smaller set is zero
  have hzero : ∀ y ∈ digitSet p m S' δ', y / p ^ h % p ^ t = 0 := by
    intro y hy
    rw [digitSet, mem_filter] at hy
    have h1 : ∀ i < t, y / p ^ (h + i) % p = 0 := by
      intro i hi
      have hmem : h + i ∈ places h t := by
        rw [places, mem_Ico]
        omega
      have hnot : h + i ∉ S := fun hc => (disjoint_left.mp hfree hc) hmem
      have h2 := hy.2 (h + i) (mem_union_right _ hmem)
      rw [hδ'] at h2
      simpa [hnot] using h2
    have h3 : ∀ n ≤ t, y / p ^ h % p ^ n = 0 := by
      intro n hn
      induction n with
      | zero => simp [Nat.mod_one]
      | succ n ih =>
        have h4 := ih (by omega)
        rw [Nat.mod_pow_succ, h4, zero_add, Nat.div_div_eq_div_mul, ← pow_add,
          h1 n (by omega), mul_zero]
    exact h3 t le_rfl
  have hinj : Set.InjOn (fun fg : ℕ × ℕ => fg.1 + p ^ h * fg.2)
      (digitSet p m S' δ' ×ˢ range (p ^ t) : Finset (ℕ × ℕ)) := by
    rintro ⟨y, v⟩ hyv ⟨y', v'⟩ hyv' heq
    rw [mem_coe, mem_product, mem_range] at hyv hyv'
    have key : ∀ y ∈ digitSet p m S' δ', ∀ v < p ^ t, (y + p ^ h * v) / p ^ h % p ^ t = v := by
      intro y hy v hv
      rw [Nat.add_mul_div_left _ _ (pow_pos hp h), Nat.add_mod, hzero y hy, zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt hv]
    simp only at heq
    have h1 := key y hyv.1 v hyv.2
    rw [heq, key y' hyv'.1 v' hyv'.2] at h1
    subst h1
    have h2 : y = y' := by omega
    rw [h2]
  refine ⟨?_, hinj⟩
  ext x
  rw [mem_image]
  constructor
  · intro hx
    rw [digitSet, mem_filter, mem_range] at hx
    set v := x / p ^ h % p ^ t with hv
    set low := x % p ^ h with hlowd
    set high := x / p ^ (h + t) with hhigh
    have hx' : x = low + p ^ h * v + p ^ (h + t) * high := hdec x
    have hlow : low < p ^ h := Nat.mod_lt _ (pow_pos hp _)
    have hvt : v < p ^ t := Nat.mod_lt _ (pow_pos hp _)
    refine ⟨(low + p ^ (h + t) * high, v), ?_, ?_⟩
    swap
    · change low + p ^ (h + t) * high + p ^ h * v = x
      rw [hx']
      ring
    rw [mem_product, mem_range]
    refine ⟨?_, hvt⟩
    rw [digitSet, mem_filter, mem_range]
    constructor
    · refine lt_of_le_of_lt ?_ hx.1
      omega
    intro k hk
    by_cases hkb : k ∈ places h t
    · have hnot : k ∉ S := fun hc => (disjoint_left.mp hfree hc) hkb
      rw [places, mem_Ico] at hkb
      rw [hδ']
      simp only [hnot, ite_false]
      exact digit_block_zero p low high h t k hp hlow hkb.1 hkb.2
    · have hkS : k ∈ S := by
        rcases mem_union.mp hk with h1 | h1
        · exact h1
        · exact absurd h1 hkb
      rw [hδ']
      simp only [hkS, ite_true]
      rw [← hx.2 k hkS]
      rw [places, mem_Ico] at hkb
      rcases lt_or_ge k h with h1 | h1
      · have e1 : low + p ^ (h + t) * high = low + p ^ h * (p ^ t * high) := by
          rw [pow_add]
          ring
        have e2 : x = low + p ^ h * (v + p ^ t * high) := by
          rw [hx', pow_add]
          ring
        rw [e1, digit_low p low _ h k hp h1]
        conv_rhs => rw [e2]
        rw [digit_low p low _ h k hp h1]
      · have h2 : h + t ≤ k := by omega
        have e1 : low + p ^ (h + t) * high = low + p ^ h * 0 + p ^ (h + t) * high := by ring
        rw [e1, digit_high p low 0 high h t k hp hlow (pow_pos hp _) h2]
        conv_rhs => rw [hx']
        rw [digit_high p low v high h t k hp hlow hvt h2]
  · rintro ⟨⟨y, v⟩, hyv, rfl⟩
    rw [mem_product, mem_range] at hyv
    obtain ⟨hy, hv⟩ := hyv
    have hz := hzero y hy
    rw [digitSet, mem_filter, mem_range] at hy
    set low := y % p ^ h with hlowd
    set high := y / p ^ (h + t) with hhigh
    have hlow : low < p ^ h := Nat.mod_lt _ (pow_pos hp _)
    have hy' : y = low + p ^ (h + t) * high := by
      have h1 := hdec y
      rwa [hz, mul_zero, add_zero] at h1
    have hx' : y + p ^ h * v = low + p ^ h * v + p ^ (h + t) * high := by
      rw [hy']
      ring
    change y + p ^ h * v ∈ digitSet p m S δ
    rw [digitSet, mem_filter, mem_range]
    constructor
    · -- the new number is below `p^m`
      have h1 : low + p ^ h * v < p ^ (h + t) := by
        rw [pow_add]
        exact digit_lt hlow hv
      have h2 : p ^ m = p ^ (h + t) * p ^ (m - (h + t)) := by
        rw [← pow_add]
        congr 1
        omega
      have h3 : high < p ^ (m - (h + t)) := by
        rw [hhigh, Nat.div_lt_iff_lt_mul (pow_pos hp _), mul_comm, ← h2]
        exact hy.1
      rw [hx', h2]
      exact digit_lt h1 h3
    intro k hk
    have hkb : k ∉ places h t := fun hc => (disjoint_left.mp hfree hk) hc
    have h1 := hy.2 k (mem_union_left _ hk)
    rw [hδ'] at h1
    simp only [hk, ite_true] at h1
    rw [← h1]
    rw [places, mem_Ico] at hkb
    rcases lt_or_ge k h with h2 | h2
    · rw [digit_low p y v h k hp h2]
    · have h3 : h + t ≤ k := by omega
      rw [hx', digit_high p low v high h t k hp hlow hv h3]
      conv_rhs => rw [hy']
      have e1 : low + p ^ (h + t) * high = low + p ^ h * 0 + p ^ (h + t) * high := by ring
      rw [e1, digit_high p low 0 high h t k hp hlow (pow_pos hp _) h3]

lemma digitSet_nonempty (p m : ℕ) (S : Finset ℕ) (δ : ℕ → ℕ) (hp : 0 < p) (hδ : ∀ k, δ k < p)
    (hS : ∀ k ∈ S, k < m) : (digitSet p m S δ).Nonempty := by
  have key : ∀ n : ℕ, ∃ x < p ^ n, ∀ k < n, x / p ^ k % p = if k ∈ S then δ k else 0 := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨x, hx, hd⟩ := ih
      set c := if n ∈ S then δ n else 0 with hc
      have hcp : c < p := by
        rw [hc]
        split_ifs
        exacts [hδ n, hp]
      refine ⟨x + p ^ n * c, by rw [pow_succ]; exact digit_lt hx hcp, fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
      · rw [digit_low p x c n k hp h, hd k h]
      · subst h
        rw [Nat.add_mul_div_left _ _ (pow_pos hp _), Nat.div_eq_of_lt hx, zero_add,
          Nat.mod_eq_of_lt hcp]
  obtain ⟨x, hx, hd⟩ := key m
  refine ⟨x, ?_⟩
  rw [digitSet, mem_filter, mem_range]
  refine ⟨hx, fun k hk => ?_⟩
  rw [hd k (hS k hk)]
  simp [hk]

lemma pow_cast_unit (p q h : ℕ) (hcop : Nat.Coprime p q) : IsUnit ((p ^ h : ℕ) : ZMod q) :=
  (ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.pow_left _ hcop)

lemma d1_law_block (p h t : ℕ) (hcop : Nat.Coprime p q) (hp : 0 < p) :
    d1 (law (q := q) (range (p ^ t)) (p ^ h))
      = 2 * ((p ^ t % q : ℕ) : ℝ) * (q - (p ^ t % q : ℕ)) / (q * (p ^ t : ℕ)) := by
  have hpt : (0 : ℝ) < (p ^ t : ℕ) := by exact_mod_cast pow_pos hp t
  have h1 : d1 (law (q := q) (range (p ^ t)) (p ^ h))
      = (∑ a : ZMod q, |(((range (p ^ t)).filter (fun v : ℕ =>
          0 + ((p ^ h : ℕ) : ZMod q) * (v : ZMod q) = a)).card : ℝ) - (p ^ t : ℕ) / q|)
          / (p ^ t : ℕ) := by
    unfold d1 law
    rw [sum_div]
    refine sum_congr rfl (fun a _ => ?_)
    rw [card_range]
    simp only [zero_add]
    rw [eq_div_iff hpt.ne', ← abs_of_pos hpt, ← abs_mul]
    congr 1
    rw [abs_of_pos hpt]
    field_simp
  rw [h1, block_dist _ _ (pow_cast_unit p q h hcop)]
  rw [div_div]

/-- **Residues of integers with many forced digits.** -/
theorem blocks {ι : Type*} (p m : ℕ) (hp : 0 < p) (hcop : Nat.Coprime p q) (h t : ι → ℕ)
    (I : Finset ι) (hI : I.Nonempty) (hm : ∀ i ∈ I, h i + t i ≤ m)
    (hdisj : (I : Set ι).Pairwise (fun i j => Disjoint (places (h i) (t i)) (places (h j) (t j))))
    (S : Finset ℕ) (hfree : ∀ i ∈ I, Disjoint S (places (h i) (t i))) (δ : ℕ → ℕ)
    (hδ : ∀ k, δ k < p) (hS : ∀ k ∈ S, k < m) :
    d1 (law (q := q) (digitSet p m S δ) 1)
      ≤ ∏ i ∈ I, 2 * ((p ^ (t i) % q : ℕ) : ℝ) * (q - (p ^ (t i) % q : ℕ)) / (q * (p ^ (t i) : ℕ)) := by
  revert S δ
  induction hI using Finset.Nonempty.cons_induction with
  | singleton i =>
    intro S hfree δ hδ hS
    have hSi : ∀ k ∈ S ∪ places (h i) (t i), k < m := fun k hk => by
      rcases mem_union.mp hk with h1 | h1
      · exact hS k h1
      · rw [places, mem_Ico] at h1
        exact lt_of_lt_of_le h1.2 (hm i (mem_singleton_self _))
    obtain ⟨hset, hinj⟩ := split_block p m (h i) (t i) S δ hp (hm i (mem_singleton_self _))
      (hfree i (mem_singleton_self _))
    set δ' : ℕ → ℕ := fun k => if k ∈ S then δ k else 0 with hδ'
    have hδ'p : ∀ k, δ' k < p := fun k => by
      rw [hδ']
      dsimp only
      split_ifs
      exacts [hδ k, hp]
    set Y := digitSet p m (S ∪ places (h i) (t i)) δ' with hY
    have hYne : Y.Nonempty := digitSet_nonempty p m _ _ hp hδ'p hSi
    have hRne : (range (p ^ (t i))).Nonempty := ⟨0, mem_range.mpr (pow_pos hp _)⟩
    rw [prod_singleton, law_sum Y (range (p ^ (t i))) 1 _ (p ^ (h i)) hset hinj, one_mul,
      ← d1_law_block p (h i) (t i) hcop hp]
    -- convolution with a probability does not increase the distance
    have h6 : d1 (conv (law (q := q) Y 1) (law (range (p ^ (t i))) (p ^ (h i))))
        ≤ d1 (law (q := q) (range (p ^ (t i))) (p ^ (h i))) := by
      have e : conv (law (q := q) Y 1) (law (range (p ^ (t i))) (p ^ (h i)))
          = conv (law (range (p ^ (t i))) (p ^ (h i))) (law Y 1) := by
        funext a
        unfold conv
        refine (Equiv.sum_comp (Equiv.subLeft a) (fun b => law (q := q) Y 1 b
          * law (range (p ^ (t i))) (p ^ (h i)) (a - b))).symm.trans
          (sum_congr rfl (fun c _ => ?_))
        simp only [Equiv.subLeft_apply]
        rw [mul_comm, sub_sub_cancel]
      rw [e]
      exact d1_conv_le_left _ _ (law_nonneg Y 1) (sum_law Y 1 hYne)
    exact h6
  | cons i s hi hs ih =>
    intro S hfree δ hδ hS
    have hmem : i ∈ cons i s hi := mem_cons_self _ _
    have hsub : ∀ j ∈ s, j ∈ cons i s hi := fun j hj => mem_cons_of_mem hj
    have hSi : ∀ k ∈ S ∪ places (h i) (t i), k < m := fun k hk => by
      rcases mem_union.mp hk with h1 | h1
      · exact hS k h1
      · rw [places, mem_Ico] at h1
        exact lt_of_lt_of_le h1.2 (hm i hmem)
    obtain ⟨hset, hinj⟩ := split_block p m (h i) (t i) S δ hp (hm i hmem) (hfree i hmem)
    set δ' : ℕ → ℕ := fun k => if k ∈ S then δ k else 0 with hδ'
    have hδ'p : ∀ k, δ' k < p := fun k => by
      rw [hδ']
      dsimp only
      split_ifs
      exacts [hδ k, hp]
    set Y := digitSet p m (S ∪ places (h i) (t i)) δ' with hY
    have hYne : Y.Nonempty := digitSet_nonempty p m _ _ hp hδ'p hSi
    have hRne : (range (p ^ (t i))).Nonempty := ⟨0, mem_range.mpr (pow_pos hp _)⟩
    have hih := ih (fun j hj => hm j (hsub j hj))
      (hdisj.mono (fun j hj => hsub j hj)) (S ∪ places (h i) (t i)) (fun j hj => by
        rw [disjoint_union_left]
        refine ⟨hfree j (hsub j hj), ?_⟩
        refine hdisj hmem (hsub j hj) (fun hc => ?_)
        exact hi (hc ▸ hj)) δ' hδ'p hSi
    rw [prod_cons, law_sum Y (range (p ^ (t i))) 1 _ (p ^ (h i)) hset hinj, one_mul,
      ← d1_law_block p (h i) (t i) hcop hp, mul_comm]
    refine le_trans (d1_conv_le _ _ (sum_law Y 1 hYne) (sum_law _ _ hRne)) ?_
    exact mul_le_mul_of_nonneg_right hih (d1_nonneg _)

/-- **At most `F` fixed places**: the distance is at most `q^(F+1) / p^(m-F)`. -/
theorem blocks_count (p m : ℕ) (hp : 0 < p) (hcop : Nat.Coprime p q) (S : Finset ℕ)
    (hS : ∀ k ∈ S, k < m) (δ : ℕ → ℕ) (hδ : ∀ k, δ k < p) :
    d1 (law (q := q) (digitSet p m S δ) 1) ≤ (q : ℝ) ^ (S.card + 1) / (p : ℝ) ^ (m - S.card) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  set st : ℕ → ℕ := fun e => (S.filter (fun s => s < e)).sup (fun s => s + 1) with hst
  set Es := insert m S with hEs
  have hstle : ∀ e, st e ≤ e := fun e => Finset.sup_le (fun s hs => (mem_filter.mp hs).2)
  have hEle : ∀ e ∈ Es, e ≤ m := fun e he => by
    rcases mem_insert.mp he with h | h
    · exact h.le
    · exact (hS e h).le
  have hplaces : ∀ e, places (st e) (e - st e) = Ico (st e) e := fun e => by
    rw [places, Nat.add_sub_cancel' (hstle e)]
  have hfree : ∀ e ∈ Es, Disjoint S (places (st e) (e - st e)) := fun e _ => by
    rw [hplaces, disjoint_left]
    intro k hkS hk
    rw [mem_Ico] at hk
    have h1 : k + 1 ≤ st e :=
      le_sup (f := fun s => s + 1) (mem_filter.mpr ⟨hkS, hk.2⟩)
    omega
  have hlt : ∀ e ∈ Es, ∀ e' ∈ Es, e < e' → Disjoint (Ico (st e) e) (Ico (st e') e') := by
    intro e he e' he' h
    rw [disjoint_left]
    intro k hk hk'
    rw [mem_Ico] at hk hk'
    have heS : e ∈ S := by
      rcases mem_insert.mp he with h1 | h1
      · have := hEle e' he'
        omega
      · exact h1
    have h1 : e + 1 ≤ st e' := le_sup (f := fun s => s + 1) (mem_filter.mpr ⟨heS, h⟩)
    omega
  have hdisj : (Es : Set ℕ).Pairwise
      (fun i j => Disjoint (places (st i) (i - st i)) (places (st j) (j - st j))) := by
    intro e he e' he' hne
    rw [hplaces, hplaces]
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt e he e' he' h
    · exact (hlt e' he' e he h).symm
  have hcover : Es.biUnion (fun e => Ico (st e) e) = range m \ S := by
    ext k
    rw [mem_biUnion, Finset.mem_sdiff, mem_range]
    constructor
    · rintro ⟨e, he, hk⟩
      have h1 := disjoint_left.mp (hfree e he)
      rw [hplaces] at h1
      rw [mem_Ico] at hk
      exact ⟨lt_of_lt_of_le hk.2 (hEle e he), fun hc => h1 hc (mem_Ico.mpr hk)⟩
    · rintro ⟨hkm, hkS⟩
      have hne : (Es.filter (fun e => k < e)).Nonempty :=
        ⟨m, mem_filter.mpr ⟨mem_insert_self _ _, hkm⟩⟩
      set e := (Es.filter (fun e => k < e)).min' hne with he
      have hemem := (Es.filter (fun e => k < e)).min'_mem hne
      rw [← he, mem_filter] at hemem
      refine ⟨e, hemem.1, mem_Ico.mpr ⟨Finset.sup_le (fun s hs => ?_), hemem.2⟩⟩
      rw [mem_filter] at hs
      by_contra hc
      have hks : k < s := by
        have : s ≠ k := fun h => hkS (h ▸ hs.1)
        omega
      have h2 : e ≤ s := min'_le _ _ (mem_filter.mpr ⟨mem_insert_of_mem hs.1, hks⟩)
      omega
  have hsum : ∑ e ∈ Es, (e - st e) = m - S.card := by
    have h1 : (Es.biUnion (fun e => Ico (st e) e)).card = ∑ e ∈ Es, (e - st e) := by
      rw [card_biUnion (fun e he e' he' hne => by
        have h3 : Disjoint (places (st e) (e - st e)) (places (st e') (e' - st e')) :=
          hdisj he he' hne
        rw [hplaces, hplaces] at h3
        exact h3)]
      exact sum_congr rfl (fun e _ => Nat.card_Ico _ _)
    have hSm : S ⊆ range m := fun k hk => mem_range.mpr (hS k hk)
    rw [← h1, hcover, card_sdiff_of_subset hSm, card_range]
  have h := blocks (q := q) p m hp hcop st (fun e => e - st e) Es ⟨m, mem_insert_self _ _⟩
    (fun e he => by
      rw [Nat.add_sub_cancel' (hstle e)]
      exact hEle e he) hdisj S hfree δ hδ hS
  have hterm : ∀ e ∈ Es, 2 * ((p ^ (e - st e) % q : ℕ) : ℝ) * (q - (p ^ (e - st e) % q : ℕ))
      / (q * (p ^ (e - st e) : ℕ)) ≤ (q : ℝ) / (p : ℝ) ^ (e - st e) := by
    intro e _
    have h1 := block_le (q := q) (p ^ (e - st e))
    have hpt : (0 : ℝ) < ((p ^ (e - st e) : ℕ) : ℝ) := by exact_mod_cast pow_pos hp _
    have h2 := div_le_div_of_nonneg_right h1 hpt.le
    rw [div_div] at h2
    refine le_trans h2 ?_
    rw [Nat.cast_pow]
    exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg hpr.le _)
  have hnn : ∀ e ∈ Es, 0 ≤ 2 * ((p ^ (e - st e) % q : ℕ) : ℝ) * (q - (p ^ (e - st e) % q : ℕ))
      / (q * (p ^ (e - st e) : ℕ)) := by
    intro e _
    have hb : ((p ^ (e - st e) % q : ℕ) : ℝ) ≤ q := by
      exact_mod_cast (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne q))).le
    refine div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (by linarith))
      (mul_nonneg hqr.le (Nat.cast_nonneg _))
  refine le_trans h (le_trans (prod_le_prod₀ hnn hterm) ?_)
  rw [prod_div_distrib, prod_const, prod_pow_eq_pow_sum, hsum]
  refine div_le_div_of_nonneg_right (pow_le_pow_right₀ hq1 ?_) (pow_nonneg hpr.le _)
  exact card_insert_le _ _

/-- the average of a bounded function differs from its mean over classes by at most `d1` -/
lemma abs_avg_sub_le (F : Finset ℕ) (σ : ℕ) (f : ZMod q → ℝ) (hf : ∀ a, |f a| ≤ 1)
    (_hF : F.Nonempty) :
    |(∑ x ∈ F, f ((σ : ZMod q) * (x : ZMod q))) / F.card - (∑ a : ZMod q, f a) / q|
      ≤ d1 (law (q := q) F σ) := by
  have h1 : (∑ x ∈ F, f ((σ : ZMod q) * (x : ZMod q))) / F.card
      = ∑ a : ZMod q, law F σ a * f a := by
    have h2 := sum_fiberwise F (fun x : ℕ => (σ : ZMod q) * (x : ZMod q))
      (fun x => f ((σ : ZMod q) * (x : ZMod q)))
    rw [← h2, sum_div]
    refine sum_congr rfl (fun a _ => ?_)
    unfold law
    rw [div_mul_eq_mul_div, ← nsmul_eq_mul, ← sum_const]
    congr 1
    exact sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])
  have h3 : (∑ a : ZMod q, f a) / q = ∑ a : ZMod q, (1 / (q : ℝ)) * f a := by
    rw [← mul_sum]
    ring
  rw [h1, h3, ← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum (fun a _ => ?_))
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf a)

/-- **An odd base, at most `L N` of `N^2` places fixed, modulus `2^s`.** -/
theorem many_forced (p L N s : ℕ) (hp : 3 ≤ p) (hodd : Odd p) (hL : 1 ≤ L) (hN : 8 * L ≤ N)
    (hs : (2 : ℝ) ^ s ≤ (p : ℝ) ^ ((N : ℝ) / (2 * L))) (S : Finset ℕ) (hS : ∀ k ∈ S, k < N ^ 2)
    (hcard : S.card ≤ L * N) (δ : ℕ → ℕ) (hδ : ∀ k, δ k < p) (f : ZMod (2 ^ s) → ℝ)
    (hf : ∀ a, |f a| ≤ 1) :
    |(∑ x ∈ digitSet p (N ^ 2) S δ, f (x : ZMod (2 ^ s))) / (digitSet p (N ^ 2) S δ).card
        - (∑ a : ZMod (2 ^ s), f a) / (2 ^ s : ℕ)| ≤ (p : ℝ) ^ (-((N : ℝ) ^ 2 / 4)) := by
  have hp0 : 0 < p := by omega
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp0
  have hcop : Nat.Coprime p (2 ^ s) := Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hodd)
  have hne := digitSet_nonempty p (N ^ 2) S δ hp0 hδ hS
  have h1 := abs_avg_sub_le (q := 2 ^ s) (digitSet p (N ^ 2) S δ) 1 f hf hne
  simp only [Nat.cast_one, one_mul] at h1
  refine le_trans h1 (le_trans (blocks_count (q := 2 ^ s) p (N ^ 2) hp0 hcop S hS δ hδ) ?_)
  have hcardN : S.card ≤ N ^ 2 := le_trans hcard (by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega))
  have hq : (((2 ^ s : ℕ)) : ℝ) ≤ (p : ℝ) ^ ((N : ℝ) / (2 * L)) := by
    push_cast
    exact hs
  have h2 : (((2 ^ s : ℕ)) : ℝ) ^ (S.card + 1)
      ≤ (p : ℝ) ^ ((N : ℝ) / (2 * L) * ((L * N + 1 : ℕ) : ℝ)) := by
    rw [rpow_mul hpr.le, rpow_natCast]
    refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hq _) (pow_le_pow_right₀ ?_ (by omega))
    exact one_le_rpow hp1 (by positivity)
  have h3 : (p : ℝ) ^ (((N ^ 2 - L * N : ℕ)) : ℝ) ≤ (p : ℝ) ^ (N ^ 2 - S.card) := by
    rw [rpow_natCast]
    exact pow_le_pow_right₀ hp1 (by omega)
  have h4 := div_le_div₀ (rpow_nonneg hpr.le _) h2 (rpow_pos_of_pos hpr _) h3
  refine le_trans h4 ?_
  rw [← rpow_sub hpr]
  refine rpow_le_rpow_of_exponent_le hp1 ?_
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hNr : 8 * (L : ℝ) ≤ N := by exact_mod_cast hN
  have hLN : L * N ≤ N ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.cast_sub hLN]
  push_cast
  have e1 : (N : ℝ) / (2 * L) * ((L : ℝ) * N + 1) = (N : ℝ) ^ 2 / 2 + N / (2 * L) := by
    field_simp
  have h5 : (L : ℝ) * N ≤ (N : ℝ) ^ 2 / 8 := by
    have h6 := mul_le_mul_of_nonneg_right hNr (Nat.cast_nonneg N)
    have e2 : 8 * (L : ℝ) * N = 8 * (L * N) := by ring
    have e3 : (N : ℝ) * N = N ^ 2 := by ring
    linarith
  have h7 : (N : ℝ) / (2 * L) ≤ (N : ℝ) ^ 2 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h8 : (8 : ℝ) ≤ N := by linarith
    have h9 : 8 * (N : ℝ) ≤ N * N := mul_le_mul_of_nonneg_right h8 (Nat.cast_nonneg N)
    have h10 : (N : ℝ) * N * 1 ≤ N * N * L := mul_le_mul_of_nonneg_left hLr (by positivity)
    have e4 : (N : ℝ) ^ 2 * (2 * L) = 2 * (N * N * L) := by ring
    linarith
  have h11 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
  rw [e1]
  linarith

/-! ### The last block of the ball of one base -/

/-- translates of a unit multiple over an interval of integers -/
lemma interval_dev (σ c : ZMod q) (hσ : IsUnit σ) (u w : ℕ) :
    ∑ a : ZMod q, |(((Ico u w).filter (fun t : ℕ => c + σ * (t : ZMod q) = a)).card : ℝ)
        - ((w - u : ℕ) : ℝ) / q| ≤ q / 2 := by
  have h1 : ∀ a : ZMod q, ((Ico u w).filter (fun t : ℕ => c + σ * (t : ZMod q) = a)).card
      = ((range (w - u)).filter (fun v : ℕ => (c + σ * u) + σ * (v : ZMod q) = a)).card := by
    intro a
    refine card_bij' (fun t _ => t - u) (fun v _ => u + v) (fun t ht => ?_) (fun v hv => ?_)
      (fun t ht => ?_) (fun v _ => ?_)
    · rw [mem_filter, mem_Ico] at ht
      rw [mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      rw [Nat.cast_sub ht.1.1, ← ht.2]
      ring
    · rw [mem_filter, mem_range] at hv
      rw [mem_filter, mem_Ico]
      refine ⟨by omega, ?_⟩
      rw [← hv.2]
      push_cast
      ring
    · rw [mem_filter, mem_Ico] at ht
      omega
    · omega
  rw [sum_congr rfl (fun a _ => by rw [h1 a]), block_dist σ _ hσ]
  exact block_le _

/-- `|H_y - 2 r T| ≤ 1` for the number of digits above `y` -/
theorem last_block_card (θ : ℕ → ℝ) (r : ℝ) (p m y : ℕ) (hp : 0 < p) (hr0 : 0 < r)
    (hr : r < 1 / 2) :
    |((H θ r p (m + 1) y).card : ℝ) - 2 * r * T p (m + 1)| ≤ 1 := by
  have hT : 0 < T p (m + 1) := T_pos hp
  have hTr : (0 : ℝ) < T p (m + 1) := by exact_mod_cast hT
  set s := (y : ℝ) / Q p (m + 1) with hs
  rw [H, ← hs, card_Win hT hr]
  set a := (T p (m + 1) : ℝ) * (θ (m + 1) - r) - s with ha
  set b := (T p (m + 1) : ℝ) * (θ (m + 1) + r) - s with hb
  have hab : b - a = 2 * r * T p (m + 1) := by
    rw [ha, hb]
    ring
  have hpos : 0 < b - a := by
    rw [hab]
    positivity
  have h1 := Int.le_ceil b
  have h2 := Int.ceil_lt_add_one b
  have h3 := Int.floor_le a
  have h4 := Int.lt_floor_add_one a
  have h5 : ⌊a⌋ < ⌈b⌉ := by
    have : (⌊a⌋ : ℝ) < ⌈b⌉ := by linarith
    exact_mod_cast this
  have hcard : ((Ints (T p (m + 1)) r (θ (m + 1)) s).card : ℤ) = ⌈b⌉ - ⌊a⌋ - 1 := by
    unfold Ints
    rw [← ha, ← hb, Int.card_Ioo, Int.toNat_of_nonneg (by omega)]
  have hcr : ((Ints (T p (m + 1)) r (θ (m + 1)) s).card : ℝ) = (⌈b⌉ : ℝ) - ⌊a⌋ - 1 := by
    exact_mod_cast hcard
  rw [hcr, ← hab, abs_le]
  constructor <;> linarith

/-- conditionally on the lower part, the residues are within `min 2 (q / H_y)` of uniform -/
theorem last_block_cond (θ : ℕ → ℝ) (r : ℝ) (p m y : ℕ) (hp : 0 < p) (hr0 : 0 < r)
    (hr : r < 1 / 2) (hcop : Nat.Coprime p q) (hne : (H θ r p (m + 1) y).Nonempty) :
    ∑ a : ZMod q, |(((H θ r p (m + 1) y).filter
          (fun t : ℕ => ((y + Q p (m + 1) * t : ℕ) : ZMod q) = a)).card : ℝ)
        - (H θ r p (m + 1) y).card / q| ≤ min (2 * ((H θ r p (m + 1) y).card : ℝ)) (q : ℝ) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hT : 0 < T p (m + 1) := T_pos hp
  set Hy := H θ r p (m + 1) y with hHy
  refine le_min ?_ ?_
  · have h1 : ∀ a : ZMod q, |((Hy.filter (fun t : ℕ => ((y + Q p (m + 1) * t : ℕ) : ZMod q) = a)).card : ℝ)
        - Hy.card / q|
        ≤ ((Hy.filter (fun t : ℕ => ((y + Q p (m + 1) * t : ℕ) : ZMod q) = a)).card : ℝ) + Hy.card / q := by
      intro a
      have h2 : (0 : ℝ) ≤ (Hy.card : ℝ) / q := by positivity
      have h3 : (0 : ℝ) ≤ ((Hy.filter (fun t : ℕ => ((y + Q p (m + 1) * t : ℕ) : ZMod q) = a)).card : ℝ) :=
        Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith
    refine le_trans (sum_le_sum (fun a _ => h1 a)) (le_of_eq ?_)
    have h4 : ∑ a : ZMod q, (((Hy.filter (fun t : ℕ => ((y + Q p (m + 1) * t : ℕ) : ZMod q) = a)).card : ℕ) : ℝ)
        = Hy.card := by
      exact_mod_cast (card_eq_sum_card_fiberwise
        (f := fun t : ℕ => ((y + Q p (m + 1) * t : ℕ) : ZMod q)) (s := Hy) (t := univ)
        (fun _ _ => mem_univ _)).symm
    rw [sum_add_distrib, h4, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    have hq0 : (q : ℝ) ≠ 0 := hqr.ne'
    field_simp
    ring
  · set s := (y : ℝ) / Q p (m + 1) with hs
    set θ' := θ (m + 1) - s / T p (m + 1) with hθ'
    have hTr : (T p (m + 1) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < T p (m + 1) := by exact_mod_cast hT
      exact this.ne'
    have hshift : Hy = Win (T p (m + 1)) r θ' 0 := by
      rw [hHy, H, ← hs, Win, Win]
      refine filter_congr (fun t _ => ?_)
      have e : ((t : ℝ) + s) / T p (m + 1) - θ (m + 1)
          = ((t : ℝ) + 0) / T p (m + 1) - θ' := by
        rw [hθ']
        field_simp
        ring
      rw [e]
    obtain ⟨a0, len, ha0, hlen, _, hmem⟩ := Win_intervals (T p (m + 1)) hT r θ' hr0 hr
    set w1 := min (a0 + len) (T p (m + 1)) with hw1
    set w2 := a0 + len - T p (m + 1) with hw2
    have hsplit : Hy = Ico a0 w1 ∪ Ico 0 w2 := by
      ext t
      rw [hshift, hmem t, mem_union, mem_Ico, mem_Ico]
      omega
    have hdisj : Disjoint (Ico a0 w1) (Ico 0 w2) := by
      rw [disjoint_left]
      intro t h1 h2
      rw [mem_Ico] at h1 h2
      omega
    have hcardH : Hy.card = (w1 - a0) + (w2 - 0) := by
      rw [hsplit, card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ico]
    set σ : ZMod q := ((Q p (m + 1) : ℕ) : ZMod q) with hσ
    have hσu : IsUnit σ := (ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.pow_left _ hcop)
    have hcast : ∀ t : ℕ, ((y + Q p (m + 1) * t : ℕ) : ZMod q) = (y : ZMod q) + σ * t := by
      intro t
      rw [hσ]
      push_cast
      ring
    have hcount : ∀ a : ZMod q,
        (((Hy.filter (fun t : ℕ => ((y + Q p (m + 1) * t : ℕ) : ZMod q) = a)).card : ℕ) : ℝ)
            - Hy.card / q
          = ((((Ico a0 w1).filter (fun t : ℕ => (y : ZMod q) + σ * t = a)).card : ℝ)
              - ((w1 - a0 : ℕ) : ℝ) / q)
            + ((((Ico 0 w2).filter (fun t : ℕ => (y : ZMod q) + σ * t = a)).card : ℝ)
              - ((w2 - 0 : ℕ) : ℝ) / q) := by
      intro a
      have h1 : Hy.filter (fun t : ℕ => ((y + Q p (m + 1) * t : ℕ) : ZMod q) = a)
          = (Ico a0 w1).filter (fun t : ℕ => (y : ZMod q) + σ * t = a)
            ∪ (Ico 0 w2).filter (fun t : ℕ => (y : ZMod q) + σ * t = a) := by
        rw [← filter_union, ← hsplit]
        exact filter_congr (fun t _ => by rw [hcast])
      rw [h1, card_union_of_disjoint (disjoint_filter_filter hdisj), hcardH]
      push_cast
      ring
    have h5 : ∑ a : ZMod q, |(((Hy.filter (fun t : ℕ => ((y + Q p (m + 1) * t : ℕ) : ZMod q) = a)).card : ℕ) : ℝ)
          - Hy.card / q|
        ≤ (q : ℝ) / 2 + q / 2 := by
      have h6 : ∀ a : ZMod q,
          |(((Hy.filter (fun t : ℕ => ((y + Q p (m + 1) * t : ℕ) : ZMod q) = a)).card : ℕ) : ℝ)
              - Hy.card / q|
            ≤ |(((Ico a0 w1).filter (fun t : ℕ => (y : ZMod q) + σ * t = a)).card : ℝ)
                - ((w1 - a0 : ℕ) : ℝ) / q|
              + |(((Ico 0 w2).filter (fun t : ℕ => (y : ZMod q) + σ * t = a)).card : ℝ)
                - ((w2 - 0 : ℕ) : ℝ) / q| := fun a => by
        rw [hcount a]
        exact abs_add_le _ _
      refine le_trans (sum_le_sum (fun a _ => h6 a)) ?_
      rw [sum_add_distrib]
      exact add_le_add (interval_dev σ _ hσu a0 w1) (interval_dev σ _ hσu 0 w2)
    linarith

/-- **The last block, averaged over the lower part.** -/
theorem last_block_avg (θ : ℕ → ℝ) (r : ℝ) (p m : ℕ) (hp : 0 < p) (hr : r < 1 / 2)
    (hcop : Nat.Coprime p q) (hT : 1 < r * (T p (m + 1) : ℝ)) (hbase : (ball θ r p m).Nonempty)
    (F : ℕ → ZMod q → ℝ) (hF : ∀ y a, |F y a| ≤ 1) :
    |avgR (ball θ r p (m + 1)) (fun x => F (x % Q p (m + 1)) (x : ZMod q))
        - avgR (ball θ r p (m + 1)) (fun x => (∑ a : ZMod q, F (x % Q p (m + 1)) a) / q)|
      ≤ min 2 ((q : ℝ) / (2 * r * T p (m + 1) - 2)) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hTr : (0 : ℝ) < T p (m + 1) := by exact_mod_cast T_pos hp
  have hr0 : 0 < r := by
    by_contra hc
    push Not at hc
    have : r * (T p (m + 1) : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hTr.le
    linarith
  set A := ball θ r p m with hA
  set X := ball θ r p (m + 1) with hX
  set Qn := Q p (m + 1) with hQn
  have hAlt : ∀ y ∈ A, y < Qn := ball_lt hp m
  set Sg := (A ×ˢ range (T p (m + 1))).filter
    (fun yt => yt.2 ∈ H θ r p (m + 1) yt.1) with hSg
  have hXeq : X = Sg.image (fun yt => yt.1 + Qn * yt.2) := rfl
  have hinj : Set.InjOn (fun yt : ℕ × ℕ => yt.1 + Qn * yt.2) (Sg : Set (ℕ × ℕ)) :=
    (injOn_digit (Q_pos hp) A (range (T p (m + 1))) hAlt).mono (coe_subset.mpr (filter_subset _ _))
  have hsum : ∀ G : ℕ → ℝ, ∑ x ∈ X, G x
      = ∑ y ∈ A, ∑ t ∈ H θ r p (m + 1) y, G (y + Qn * t) := by
    intro G
    rw [hXeq, sum_image hinj, hSg, sum_filter, sum_product]
    refine sum_congr rfl (fun y _ => ?_)
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext t
    rw [mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨mem_H_lt h, h⟩⟩
  have hcard : (X.card : ℝ) = ∑ y ∈ A, ((H θ r p (m + 1) y).card : ℝ) := by
    have h1 := hsum (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at h1
    exact h1
  have hmod : ∀ y ∈ A, ∀ t, (y + Qn * t) % Qn = y := fun y hy t => by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hAlt y hy)]
  have hHcard : ∀ y, 2 * r * (T p (m + 1) : ℝ) - 1 ≤ ((H θ r p (m + 1) y).card : ℝ) := by
    intro y
    have h1 := (abs_le.mp (last_block_card θ r p m y hp hr0 hr)).1
    linarith
  have hden : (0 : ℝ) < 2 * r * (T p (m + 1) : ℝ) - 2 := by nlinarith
  set ε := min 2 ((q : ℝ) / (2 * r * T p (m + 1) - 2)) with hε
  have hε0 : 0 ≤ ε := le_min zero_le_two (div_nonneg hqr.le hden.le)
  have hfib : ∀ y ∈ A, |∑ t ∈ H θ r p (m + 1) y, F y ((y + Qn * t : ℕ) : ZMod q)
        - ∑ t ∈ H θ r p (m + 1) y, (∑ a : ZMod q, F y a) / q|
      ≤ ε * (H θ r p (m + 1) y).card := by
    intro y _
    set Hy := H θ r p (m + 1) y with hHy
    have hcy : 2 * r * (T p (m + 1) : ℝ) - 1 ≤ (Hy.card : ℝ) := hHcard y
    have hcpos : (0 : ℝ) < (Hy.card : ℝ) := by linarith
    have hne : Hy.Nonempty := by
      rw [← card_pos]
      exact_mod_cast hcpos
    have h1 := last_block_cond (q := q) θ r p m y hp hr0 hr hcop (hHy ▸ hne)
    rw [← hHy, ← hQn] at h1
    have h2 : ∑ t ∈ Hy, F y ((y + Qn * t : ℕ) : ZMod q) - ∑ t ∈ Hy, (∑ a : ZMod q, F y a) / q
        = ∑ a : ZMod q, F y a * ((((Hy.filter (fun t : ℕ => ((y + Qn * t : ℕ) : ZMod q) = a)).card : ℕ) : ℝ)
            - Hy.card / q) := by
      have h3 := sum_fiberwise Hy (fun t : ℕ => ((y + Qn * t : ℕ) : ZMod q))
        (fun t => F y ((y + Qn * t : ℕ) : ZMod q))
      have h4 : ∀ a : ZMod q, ∑ t ∈ Hy.filter (fun t : ℕ => ((y + Qn * t : ℕ) : ZMod q) = a),
            F y ((y + Qn * t : ℕ) : ZMod q)
          = F y a * (((Hy.filter (fun t : ℕ => ((y + Qn * t : ℕ) : ZMod q) = a)).card : ℕ) : ℝ) := by
        intro a
        rw [sum_congr rfl (fun t ht => by rw [(mem_filter.mp ht).2]), sum_const, nsmul_eq_mul,
          mul_comm]
      have h5 : ∑ t ∈ Hy, (∑ a : ZMod q, F y a) / q = ∑ a : ZMod q, F y a * (Hy.card / q) := by
        rw [sum_const, nsmul_eq_mul, ← sum_mul]
        ring
      rw [← h3, sum_congr rfl (fun a _ => h4 a), h5, ← sum_sub_distrib]
      exact sum_congr rfl (fun a _ => (mul_sub _ _ _).symm)
    rw [h2]
    have h6 : ∀ a : ZMod q,
        |F y a * ((((Hy.filter (fun t : ℕ => ((y + Qn * t : ℕ) : ZMod q) = a)).card : ℕ) : ℝ)
            - Hy.card / q)|
          ≤ |(((Hy.filter (fun t : ℕ => ((y + Qn * t : ℕ) : ZMod q) = a)).card : ℕ) : ℝ)
            - Hy.card / q| := fun a => by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hF y a)
    refine le_trans (abs_sum_le_sum_abs _ _) (le_trans (sum_le_sum (fun a _ => h6 a))
      (le_trans h1 ?_))
    rw [hε, min_mul_of_nonneg _ _ hcpos.le]
    refine min_le_min le_rfl ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    exact mul_le_mul_of_nonneg_left (by linarith) hqr.le
  have hXne : X.Nonempty := by
    obtain ⟨y, hy⟩ := hbase
    rw [← card_pos]
    have h1 : (0 : ℝ) < (X.card : ℝ) := by
      rw [hcard]
      refine lt_of_lt_of_le ?_ (single_le_sum (fun z _ => Nat.cast_nonneg _) hy)
      have := hHcard y
      linarith
    exact_mod_cast h1
  have hXc : (0 : ℝ) < X.card := by exact_mod_cast hXne.card_pos
  have hfirst : ∑ x ∈ X, F (x % Qn) (x : ZMod q)
      = ∑ y ∈ A, ∑ t ∈ H θ r p (m + 1) y, F y ((y + Qn * t : ℕ) : ZMod q) := by
    rw [hsum]
    exact sum_congr rfl (fun y hy => sum_congr rfl (fun t _ => by rw [hmod y hy]))
  have hsecond : ∑ x ∈ X, (∑ a : ZMod q, F (x % Qn) a) / q
      = ∑ y ∈ A, ∑ t ∈ H θ r p (m + 1) y, (∑ a : ZMod q, F y a) / q := by
    rw [hsum]
    exact sum_congr rfl (fun y hy => sum_congr rfl (fun t _ => by rw [hmod y hy]))
  unfold avgR
  rw [hfirst, hsecond, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hXc, div_le_iff₀ hXc,
    hcard, mul_sum]
  exact le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum hfib)

end ThreePrimesDigitsM60
