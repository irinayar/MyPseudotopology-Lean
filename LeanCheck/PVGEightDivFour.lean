import LeanCheck.PVGEightSupport
import Mathlib.Tactic.LinearCombination

/-!
# At least `n + 4` patterns when `4 ∣ n` and `n ≥ 12`

Inner products of used patterns are multiples of `4`. A used pattern is called
*flat* if its inner products with all other used patterns are `0` or `-4`. The proof counts
the flat patterns: they lie in at most three groups, and each group has at most `n / 4 + 1`
of them.

Main results:
* `IsBoundaryLaw.pair_moment`: the second moments `E[(x · X) (y · X)] = n / (n - 1) * (x · y)`;
* `IsBoundaryLaw.atom_four`: every used pattern has probability at most `n / ((n - 1) (n + 4))`;
* `IsBoundaryLaw.flat_card`: at most `3 (n + 4) / 4` flat patterns;
* `IsBoundaryLaw.lower_four_strong`: at least `n + 4` patterns if `4 ∣ n` and `n ≥ 12`;
* the bounds for 12, 16, 20, 24 and 28 sites.
-/

open Finset

namespace PVGEight

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- The inner product of two patterns. -/
def dot (x y : V → ℤ) : ℤ := ∑ v, x v * y v

omit [DecidableEq V] in
theorem dot_comm (x y : V → ℤ) : dot x y = dot y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

variable {s : Finset (V → ℤ)} {p : (V → ℤ) → ℝ}

omit [DecidableEq V] in
theorem IsBoundaryLaw.dot_self (h : IsBoundaryLaw s p) {x : V → ℤ} (hx : x ∈ s) :
    dot x x = Fintype.card V := self_product (h.sign x hx)

theorem IsBoundaryLaw.dot_dvd (h : IsBoundaryLaw s p) (h4 : 4 ∣ Fintype.card V)
    (hV : 2 ≤ Fintype.card V) {x y : V → ℤ} (hx : x ∈ s) (hy : y ∈ s) : (4 : ℤ) ∣ dot x y := by
  have := four_dvd (h.sign x hx) (h.sign y hy) (h.balanced hV hx) (h.balanced hV hy)
  unfold dot; omega

/-- The second moments of the inner products with two balanced vectors. -/
theorem IsBoundaryLaw.pair_moment (h : IsBoundaryLaw s p) (hV : 2 ≤ Fintype.card V)
    {x y : V → ℤ} (bx : ∑ v, x v = 0) (by' : ∑ v, y v = 0) :
    ∑ z ∈ s, p z * ((dot x z : ℝ) * (dot y z : ℝ))
      = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) * (dot x y : ℝ) := by
  have hm : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  have h1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  have bx' : ∑ v, (x v : ℝ) = 0 := by exact_mod_cast bx
  have by'' : ∑ v, (y v : ℝ) = 0 := by exact_mod_cast by'
  have a := h.second_moment (fun v => (x v : ℝ) + y v)
  have b := h.second_moment (fun v => (x v : ℝ) - y v)
  simp only [sum_add_distrib, sum_sub_distrib, bx', by''] at a b
  have e : ∀ z : V → ℤ, (dot x z : ℝ) * (dot y z : ℝ)
      = ((∑ v, ((x v : ℝ) + y v) * (z v : ℝ)) ^ 2 - (∑ v, ((x v : ℝ) - y v) * (z v : ℝ)) ^ 2) / 4 := by
    intro z
    simp only [dot, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
    push_cast; ring
  have q : ∑ v, ((x v : ℝ) + y v) ^ 2 - ∑ v, ((x v : ℝ) - y v) ^ 2 = 4 * (dot x y : ℝ) := by
    rw [← sum_sub_distrib, dot]; push_cast; rw [mul_sum]
    exact sum_congr rfl fun v _ => by ring
  have l : ∑ z ∈ s, p z * ((dot x z : ℝ) * (dot y z : ℝ))
      = (∑ z ∈ s, p z * (∑ v, ((x v : ℝ) + y v) * (z v : ℝ)) ^ 2
        - ∑ z ∈ s, p z * (∑ v, ((x v : ℝ) - y v) * (z v : ℝ)) ^ 2) / 4 := by
    rw [← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun z _ => by rw [e]; ring
  have c : (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)
      = 1 - -1 / ((Fintype.card V : ℝ) - 1) := by field_simp; ring
  rw [l, a, b, c]
  linear_combination (1 - -1 / ((Fintype.card V : ℝ) - 1)) / 4 * q

omit [DecidableEq V] in
theorem IsBoundaryLaw.first_moment (h : IsBoundaryLaw s p) (x : V → ℤ) :
    ∑ z ∈ s, p z * (dot x z : ℝ) = 0 := by
  simp only [dot]; push_cast
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun v _ => ?_
  calc ∑ y ∈ s, p y * ((x v : ℝ) * (y v : ℝ)) = (x v : ℝ) * ∑ y ∈ s, p y * (y v : ℝ) := by
        rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    _ = 0 := by rw [h.fair v, mul_zero]

/-- `E[(x · X) (x · X + 4)] = n ^ 2 / (n - 1)`. -/
theorem IsBoundaryLaw.excess_moment (h : IsBoundaryLaw s p) (hV : 2 ≤ Fintype.card V)
    {x : V → ℤ} (hx : x ∈ s) :
    ∑ z ∈ s, p z * ((dot x z : ℝ) * ((dot x z : ℝ) + 4))
      = (Fintype.card V : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) := by
  have a := h.pair_moment hV (h.balanced hV hx) (h.balanced hV hx)
  have b := h.first_moment x
  rw [h.dot_self hx] at a
  have : ∑ z ∈ s, p z * ((dot x z : ℝ) * ((dot x z : ℝ) + 4))
      = ∑ z ∈ s, p z * ((dot x z : ℝ) * (dot x z : ℝ)) + 4 * ∑ z ∈ s, p z * (dot x z : ℝ) := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun z _ => by ring
  rw [this, a, b]; push_cast; ring

/-- For multiples of `4`, `d (d + 4)` is `0` at `0` and `-4` and at least `32` otherwise. -/
theorem excess_cases {d : ℤ} (hd : 4 ∣ d) : (d = 0 ∨ d = -4) ∨ 32 ≤ d * (d + 4) := by
  obtain ⟨k, rfl⟩ := hd
  by_cases h0 : k = 0
  · simp [h0]
  by_cases h1 : k = -1
  · simp [h1]
  right
  rcases lt_or_ge 0 k with h | h
  · nlinarith
  · have : k + 2 ≤ 0 := by omega
    nlinarith

theorem excess_nonneg {d : ℤ} (hd : 4 ∣ d) : 0 ≤ d * (d + 4) := by
  rcases excess_cases hd with (h | h) | h
  · simp [h]
  · simp [h]
  · omega

/-- The used patterns whose products with all other used patterns are `0` or `-4`. -/
def flat (s : Finset (V → ℤ)) : Finset (V → ℤ) :=
  s.filter fun x => ∀ y ∈ s, y ≠ x → dot x y = 0 ∨ dot x y = -4

omit [DecidableEq V] in
theorem mem_flat {x : V → ℤ} :
    x ∈ flat s ↔ x ∈ s ∧ ∀ y ∈ s, y ≠ x → dot x y = 0 ∨ dot x y = -4 := mem_filter

/-- A flat pattern has probability `n / ((n - 1) (n + 4))`. -/
theorem IsBoundaryLaw.flat_mass (h : IsBoundaryLaw s p) (hV : 2 ≤ Fintype.card V)
    {x : V → ℤ} (hx : x ∈ flat s) :
    p x * (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) + 4)) = Fintype.card V := by
  have hm : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  obtain ⟨hs, hf⟩ := mem_flat.mp hx
  have a := h.excess_moment hV hs
  rw [sum_eq_single_of_mem x hs (fun y hy hne => by
    rcases hf y hy hne with e | e <;> simp [e]), h.dot_self hs] at a
  have h1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (Fintype.card V : ℝ) ≠ 0 := by linarith
  push_cast at a
  rw [eq_div_iff h1] at a
  apply mul_right_cancel₀ h2
  linear_combination a

/-- No used pattern has a larger probability. -/
theorem IsBoundaryLaw.atom_four (h : IsBoundaryLaw s p) (h4 : 4 ∣ Fintype.card V)
    (hV : 2 ≤ Fintype.card V) {x : V → ℤ} (hx : x ∈ s) :
    p x * (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) + 4)) ≤ Fintype.card V := by
  have hm : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  have a := h.excess_moment hV hx
  have nn : ∀ y ∈ s, 0 ≤ p y * ((dot x y : ℝ) * ((dot x y : ℝ) + 4)) := fun y hy =>
    mul_nonneg (h.pos y hy).le (by exact_mod_cast excess_nonneg (h.dot_dvd h4 hV hx hy))
  have b := single_le_sum nn hx
  rw [a, h.dot_self hx] at b
  have h1 : 0 < (Fintype.card V : ℝ) - 1 := by linarith
  push_cast at b
  rw [le_div_iff₀ h1] at b
  refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < Fintype.card V)
  linarith

/-- The group of a pattern: the used patterns that are not orthogonal to it. -/
def grp (s : Finset (V → ℤ)) (x : V → ℤ) : Finset (V → ℤ) := s.filter fun z => dot x z ≠ 0

/-- The group of a flat pattern has mass `n / (4 (n - 1))`. -/
theorem IsBoundaryLaw.grp_mass (h : IsBoundaryLaw s p) (hV : 2 ≤ Fintype.card V)
    {x : V → ℤ} (hx : x ∈ flat s) :
    (∑ z ∈ grp s x, p z) * (4 * ((Fintype.card V : ℝ) - 1)) = Fintype.card V := by
  have hm : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  obtain ⟨hs, hf⟩ := mem_flat.mp hx
  have a := h.first_moment x
  have b := h.flat_mass hV hx
  have e : ∑ z ∈ s, p z * (dot x z : ℝ) + 4 * ∑ z ∈ grp s x, p z
      = p x * ((Fintype.card V : ℝ) + 4) := by
    rw [grp, sum_filter, mul_sum, ← sum_add_distrib, sum_eq_single_of_mem x hs]
    · rw [h.dot_self hs, ite_eq_left (by omega)]; push_cast; ring
    · intro y hy hne
      rcases hf y hy hne with e | e
      · simp [e]
      · rw [e, ite_eq_left (by norm_num)]; push_cast; ring
  rw [a, zero_add] at e
  linear_combination ((Fintype.card V : ℝ) - 1) * e + b

/-- Orthogonal flat patterns have disjoint groups. -/
theorem IsBoundaryLaw.grp_disjoint (h : IsBoundaryLaw s p) (hV : 2 ≤ Fintype.card V)
    {x y : V → ℤ} (hx : x ∈ flat s) (hy : y ∈ flat s) (hxy : dot x y = 0) :
    Disjoint (grp s x) (grp s y) := by
  obtain ⟨hxs, hxf⟩ := mem_flat.mp hx
  obtain ⟨hys, hyf⟩ := mem_flat.mp hy
  have a := h.pair_moment hV (h.balanced hV hxs) (h.balanced hV hys)
  rw [hxy, Int.cast_zero, mul_zero] at a
  have nn : ∀ z ∈ s, 0 ≤ p z * ((dot x z : ℝ) * (dot y z : ℝ)) := by
    intro z hz
    refine mul_nonneg (h.pos z hz).le ?_
    by_cases h1 : z = x
    · subst h1; rw [dot_comm y z, hxy]; simp
    by_cases h2 : z = y
    · subst h2; rw [hxy]; simp
    rcases hxf z hz h1 with e | e <;> rcases hyf z hz h2 with e' | e' <;> rw [e, e'] <;> norm_num
  rw [disjoint_left]
  intro z hz1 hz2
  obtain ⟨hz, d1⟩ := mem_filter.mp hz1
  obtain ⟨-, d2⟩ := mem_filter.mp hz2
  have := (sum_eq_zero_iff_of_nonneg nn).mp a z hz
  rcases mul_eq_zero.mp this with e | e
  · exact absurd e (h.pos z hz).ne'
  · rcases mul_eq_zero.mp e with e | e
    · exact d1 (by exact_mod_cast e)
    · exact d2 (by exact_mod_cast e)

/-- A set of pairwise orthogonal flat patterns has at most three elements. -/
theorem IsBoundaryLaw.orthogonal_card (h : IsBoundaryLaw s p) (hV : 2 ≤ Fintype.card V)
    {B : Finset (V → ℤ)} (hB : B ⊆ flat s) (ho : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → dot x y = 0) :
    B.card ≤ 3 := by
  have hm : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  have dis : ((B : Set (V → ℤ))).PairwiseDisjoint (grp s) := fun x hx y hy hne =>
    h.grp_disjoint hV (hB hx) (hB hy) (ho x hx y hy hne)
  have le : ∑ x ∈ B, ∑ z ∈ grp s x, p z ≤ 1 := by
    rw [← sum_biUnion dis, ← h.total]
    exact sum_le_sum_of_subset_of_nonneg
      (biUnion_subset.mpr fun x _ => filter_subset _ _) (fun z hz _ => (h.pos z hz).le)
  have e : (∑ x ∈ B, ∑ z ∈ grp s x, p z) * (4 * ((Fintype.card V : ℝ) - 1))
      = B.card * Fintype.card V := by
    rw [sum_mul, sum_congr rfl fun x hx => h.grp_mass hV (hB hx)]; simp
  by_contra hc
  have h4 : (4 : ℝ) ≤ B.card := by exact_mod_cast (by omega : 4 ≤ B.card)
  nlinarith

/-- There are at most `3 (n + 4) / 4` flat patterns. -/
theorem IsBoundaryLaw.flat_card (h : IsBoundaryLaw s p) (hV : 2 ≤ Fintype.card V) :
    4 * (flat s).card ≤ 3 * (Fintype.card V + 4) := by
  have hm : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  let F := (flat s).powerset.filter fun B => ∀ x ∈ B, ∀ y ∈ B, x ≠ y → dot x y = 0
  have hF : F.Nonempty := ⟨∅, by simp [F]⟩
  obtain ⟨B, hBF, hmax⟩ := exists_max_image F card hF
  obtain ⟨hB, ho⟩ := mem_filter.mp hBF
  rw [mem_powerset] at hB
  have cover : flat s ⊆ B.biUnion fun x => grp s x ∩ flat s := by
    intro z hz
    by_contra hn
    have hz' : ∀ x ∈ B, dot x z = 0 := by
      intro x hx
      by_contra hd
      exact hn (mem_biUnion.mpr ⟨x, hx, mem_inter.mpr
        ⟨mem_filter.mpr ⟨(mem_flat.mp hz).1, hd⟩, hz⟩⟩)
    have hzB : z ∉ B := fun hzB => by
      have := hz' z hzB
      rw [h.dot_self (mem_flat.mp hz).1] at this; omega
    have : insert z B ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hz hB), ?_⟩
      intro x hx y hy hne
      rcases mem_insert.mp hx with rfl | hx1 <;> rcases mem_insert.mp hy with rfl | hy1
      · exact absurd rfl hne
      · rw [dot_comm]; exact hz' y hy1
      · exact hz' x hx1
      · exact ho x hx1 y hy1 hne
    have := hmax _ this
    rw [card_insert_of_notMem hzB] at this
    omega
  have each : ∀ x ∈ B, (4 : ℕ) * (grp s x ∩ flat s).card ≤ Fintype.card V + 4 := by
    intro x hx
    have a := h.grp_mass hV (hB hx)
    have b : ∑ z ∈ grp s x ∩ flat s, p z ≤ ∑ z ∈ grp s x, p z :=
      sum_le_sum_of_subset_of_nonneg inter_subset_left
        (fun z hz _ => (h.pos z (mem_filter.mp hz).1).le)
    have c : (∑ z ∈ grp s x ∩ flat s, p z) * (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) + 4))
        = (grp s x ∩ flat s).card * Fintype.card V := by
      rw [sum_mul, sum_congr rfl fun z hz => h.flat_mass hV (mem_inter.mp hz).2]; simp
    have d := mul_le_mul_of_nonneg_right b (by nlinarith :
      (0 : ℝ) ≤ ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) + 4))
    rw [c] at d
    have f : (4 : ℝ) * (grp s x ∩ flat s).card ≤ (Fintype.card V : ℝ) + 4 := by
      refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < Fintype.card V)
      linear_combination 4 * d + ((Fintype.card V : ℝ) + 4) * a
    exact_mod_cast f
  have hc := h.orthogonal_card hV hB ho
  have := (card_le_card cover).trans card_biUnion_le
  have t : ∑ x ∈ B, 4 * (grp s x ∩ flat s).card ≤ B.card * (Fintype.card V + 4) := by
    rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum each
  rw [← mul_sum] at t
  have := Nat.mul_le_mul_right (Fintype.card V + 4) hc
  omega

/-- **Main theorem.** If `4 ∣ n` and `n ≥ 12`, a boundary law on `n` sites uses at least
`n + 4` patterns. -/
theorem IsBoundaryLaw.lower_four_strong (h : IsBoundaryLaw s p) (h4 : 4 ∣ Fintype.card V)
    (h12 : 12 ≤ Fintype.card V) : Fintype.card V + 4 ≤ s.card := by
  have hV : 2 ≤ Fintype.card V := by omega
  have hm : (12 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h12
  have hfc : (4 : ℝ) * (flat s).card ≤ 3 * ((Fintype.card V : ℝ) + 4) := by
    exact_mod_cast h.flat_card hV
  have fm : (∑ x ∈ flat s, p x) * (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) + 4))
      = (flat s).card * Fintype.card V := by
    rw [sum_mul, sum_congr rfl fun z hz => h.flat_mass hV hz]; simp
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have h1 : 0 < n - 1 := by linarith
  have tot : ∑ y ∈ s, ∑ x ∈ s, p y * ((dot x y : ℝ) * ((dot x y : ℝ) + 4))
      = s.card * (n ^ 2 / (n - 1)) := by
    rw [sum_comm, sum_congr rfl fun x hx => h.excess_moment hV hx]; simp [hn]
  have low : ∀ y ∈ s, p y * (n * (n + 4)) + 32 * (p y - if y ∈ flat s then p y else 0)
      ≤ ∑ x ∈ s, p y * ((dot x y : ℝ) * ((dot x y : ℝ) + 4)) := by
    intro y hy
    have nn : ∀ x ∈ s, 0 ≤ p y * ((dot x y : ℝ) * ((dot x y : ℝ) + 4)) := fun x hx =>
      mul_nonneg (h.pos y hy).le (by exact_mod_cast excess_nonneg (h.dot_dvd h4 hV hx hy))
    rw [← add_sum_erase s _ hy, h.dot_self hy, Int.cast_natCast]
    refine add_le_add (le_of_eq (by rw [hn])) ?_
    have nn' : ∀ x ∈ s.erase y, 0 ≤ p y * ((dot x y : ℝ) * ((dot x y : ℝ) + 4)) :=
      fun x hx => nn x (mem_of_mem_erase hx)
    by_cases hf : y ∈ flat s
    · rw [ite_eq_left hf, sub_self, mul_zero]; exact sum_nonneg nn'
    · rw [ite_eq_right hf, sub_zero]
      have : ∃ x ∈ s, x ≠ y ∧ ¬ (dot y x = 0 ∨ dot y x = -4) := by
        by_contra hc
        refine hf (mem_flat.mpr ⟨hy, fun x hx hne => ?_⟩)
        by_contra h'
        exact hc ⟨x, hx, hne, h'⟩
      obtain ⟨x, hx, hne, hd⟩ := this
      refine le_trans ?_ (single_le_sum nn' (mem_erase.mpr ⟨hne, hx⟩))
      rw [dot_comm] at hd
      have := (excess_cases (h.dot_dvd h4 hV hx hy)).resolve_left hd
      have : (32 : ℝ) ≤ (dot x y : ℝ) * ((dot x y : ℝ) + 4) := by exact_mod_cast this
      nlinarith [h.pos y hy]
  have key := sum_le_sum low
  rw [tot, sum_add_distrib, ← sum_mul, h.total, ← mul_sum, sum_sub_distrib, h.total,
    ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (show flat s ⊆ s from filter_subset _ _)] at key
  by_contra hlt
  have hc : (s.card : ℝ) ≤ n + 3 := by
    have : s.card ≤ Fintype.card V + 3 := by omega
    rw [hn]; exact_mod_cast this
  have k2 : (s.card : ℝ) * (n ^ 2 / (n - 1)) ≤ (n + 3) * (n ^ 2 / (n - 1)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  set W := ∑ x ∈ flat s, p x with hW
  have hW2 : W * (4 * (n - 1)) ≤ 3 * n := by
    refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < n + 4)
    nlinarith
  have k3 := key.trans k2
  rw [← mul_div_assoc, le_div_iff₀ h1] at k3
  nlinarith

theorem S_lower_four_strong {n k : ℕ} (h : HasLaw (Fin n) k) (h4 : 4 ∣ n) (h12 : 12 ≤ n) :
    n + 4 ≤ S n := by
  obtain ⟨s, p, hp, hc⟩ : HasLaw (Fin n) (S n) := Nat.sInf_mem (s := {k | HasLaw (Fin n) k}) ⟨k, h⟩
  have := hp.lower_four_strong (by simpa using h4) (by simpa using h12)
  rw [Fintype.card_fin] at this; omega

theorem S_twelve' : 16 ≤ S 12 ∧ S 12 ≤ 18 :=
  ⟨S_lower_four_strong hasLaw_12 (by norm_num) (by norm_num), S_le hasLaw_12⟩
theorem S_sixteen : 20 ≤ S 16 ∧ S 16 ≤ 26 :=
  ⟨S_lower_four_strong hasLaw_16 (by norm_num) (by norm_num), S_le hasLaw_16⟩
theorem S_twenty : 24 ≤ S 20 ∧ S 20 ≤ 30 :=
  ⟨S_lower_four_strong hasLaw_20 (by norm_num) (by norm_num), S_le hasLaw_20⟩
theorem S_twentyfour : 28 ≤ S 24 ∧ S 24 ≤ 34 :=
  ⟨S_lower_four_strong hasLaw_24 (by norm_num) (by norm_num), S_le hasLaw_24⟩
theorem S_twentyeight : 32 ≤ S 28 ∧ S 28 ≤ 38 :=
  ⟨S_lower_four_strong hasLaw_28 (by norm_num) (by norm_num), S_le hasLaw_28⟩

end PVGEight
