import LeanCheck.PVGEightLine
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Vectors with integer inner products in a space of small dimension

The counting part of the proof that a boundary law on `n` sites uses at least `n + 5` patterns
if `4 ∣ n` and `n ≥ 16`. The vectors `t x` have squared length more than `1`, integer inner
products with each other, and inner product `1` with a vector `ω` of squared length
`m - 1 / ν`. Few of them can be short, but their lengths have a given weighted mean.
-/

open Finset Module

namespace PVGEight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

theorem cs (v w : E) : ⟪v, w⟫ ^ 2 ≤ ⟪v, v⟫ * ⟪w, w⟫ := by
  have := real_inner_mul_inner_self_le v w
  rw [pow_two]; exact this

theorem class_sum {κ τ : Type*} [Fintype κ] [Fintype τ] [DecidableEq τ] (ρ : κ → τ) (c : κ → ℝ) :
    ∑ x, ∑ y, c x * c y * (if ρ x = ρ y then 1 else 0)
      = ∑ r, (∑ x, if ρ x = r then c x else 0) ^ 2 := by
  simp_rw [pow_two, sum_mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single (ρ x)]
  · by_cases h : ρ x = ρ y
    · simp [h]
    · simp [h, Ne.symm h]
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

variable {κ : Type*} [DecidableEq κ]

/-- Vectors longer than `1` whose products are `0` or `1`, with `1` an equivalence relation,
are linearly independent. -/
theorem pathfree_card [FiniteDimensional ℝ E] (t : κ → E) (L : Finset κ)
    (h1 : ∀ x ∈ L, 1 < ⟪t x, t x⟫)
    (h01 : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ⟪t x, t y⟫ = 0 ∨ ⟪t x, t y⟫ = 1)
    (hp : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, x ≠ y → y ≠ z → x ≠ z → ⟪t x, t y⟫ = 1 → ⟪t y, t z⟫ = 1 →
      ⟪t x, t z⟫ = 1) : L.card ≤ finrank ℝ E := by
  have li : LinearIndependent ℝ (fun x : L => t x) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    classical
    let ρ : L → Finset L := fun x => univ.filter fun y => y = x ∨ ⟪t x, t y⟫ = 1
    have hρ : ∀ x y : L, ⟪t x, t y⟫
        = (if x = y then ⟪t x, t x⟫ - 1 else 0) + (if ρ x = ρ y then 1 else 0) := by
      intro x y
      by_cases e : x = y
      · subst e; simp
      · have ne : (x : κ) ≠ y := fun h => e (Subtype.ext h)
        rw [ite_eq_right e, zero_add]
        rcases h01 x x.2 y y.2 ne with g | g
        · rw [g, ite_eq_right]
          intro h
          have : y ∈ ρ x := by rw [h]; simp [ρ]
          rcases (mem_filter.mp this).2 with h | h
          · exact e h.symm
          · rw [g] at h; norm_num at h
        · rw [g, ite_eq_left]
          ext z
          simp only [ρ, mem_filter, mem_univ, true_and]
          constructor
          · rintro (rfl | h)
            · right; rw [real_inner_comm]; exact g
            · by_cases hz : z = y
              · left; exact hz
              · right
                have hx : (x : κ) ≠ z := by
                  intro h'
                  rw [← h'] at h
                  exact absurd h (h1 x x.2).ne'
                exact hp y y.2 x x.2 z z.2 (Ne.symm ne) hx (fun h => hz (Subtype.ext h.symm))
                  (by rw [real_inner_comm]; exact g) h
          · rintro (rfl | h)
            · right; exact g
            · by_cases hz : z = x
              · left; exact hz
              · right
                have hy : (y : κ) ≠ z := by
                  intro h'
                  rw [← h'] at h
                  exact absurd h (h1 y y.2).ne'
                exact hp x x.2 y y.2 z z.2 ne hy (fun h => hz (Subtype.ext h.symm)) g h
    have e : ⟪∑ x, c x • t x, ∑ y, c y • t y⟫
        = ∑ x : L, (⟪t x, t x⟫ - 1) * c x ^ 2
          + ∑ r, (∑ x, if ρ x = r then c x else 0) ^ 2 := by
      rw [← class_sum, ← sum_add_distrib, sum_inner]
      refine sum_congr rfl fun x _ => ?_
      rw [inner_sum]
      simp only [real_inner_smul_left, real_inner_smul_right]
      have : ∀ y : L, c y * (c x * ⟪t x, t y⟫)
          = (if x = y then (⟪t x, t x⟫ - 1) * c x ^ 2 else 0)
            + c x * c y * (if ρ x = ρ y then 1 else 0) := by
        intro y
        rw [hρ x y]
        by_cases h : x = y
        · subst h; simp; ring
        · simp only [h, ite_false]; split_ifs <;> ring
      rw [sum_congr rfl fun y _ => this y, sum_add_distrib]
      simp
    have hc' : ∑ x : L, c x • t x = 0 := hc
    rw [hc', inner_zero_left] at e
    have p1 : ∀ x ∈ (univ : Finset L), 0 ≤ (⟪t x, t x⟫ - 1) * c x ^ 2 := fun x _ =>
      mul_nonneg (by linarith [h1 x x.2]) (sq_nonneg _)
    have p2 : 0 ≤ ∑ r, (∑ x, if ρ x = r then c x else 0) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have z : ∑ x : L, (⟪t x, t x⟫ - 1) * c x ^ 2 = 0 :=
      le_antisymm (by linarith) (sum_nonneg p1)
    intro x
    have := (sum_eq_zero_iff_of_nonneg p1).mp z x (mem_univ _)
    rcases mul_eq_zero.mp this with h | h
    · linarith [h1 x x.2]
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp h
  have := li.fintype_card_le_finrank
  simpa using this

/-- Two vectors shorter than `√2` with an integer product: the product is `0` or `1`. -/
theorem prod_cases {t t' ω : E} {W r : ℝ} (hW : 0 < W) (o : ⟪t, ω⟫ = 1) (o' : ⟪t', ω⟫ = 1)
    (w : ⟪ω, ω⟫ ≤ W) (i : ∃ z : ℤ, ⟪t, t'⟫ = z) (r2 : r ≤ 2) (neg : W * (2 * r - 2) ≤ 4)
    (h1 : 1 < ⟪t, t⟫) (h1' : 1 < ⟪t', t'⟫) (h : ⟪t, t⟫ < r) (h' : ⟪t', t'⟫ < r) :
    ⟪t, t'⟫ = 0 ∨ ⟪t, t'⟫ = 1 := by
  obtain ⟨z, hz⟩ := i
  have a := cs t t'
  rw [hz] at a ⊢
  have b : ((z : ℝ)) ^ 2 < 4 := by nlinarith
  have b' : z ^ 2 < 4 := by exact_mod_cast b
  have z1 : -2 < z := by nlinarith
  have z2 : z < 2 := by nlinarith
  have z3 : z ≠ -1 := by
    rintro rfl
    have c := cs (t + t') ω
    rw [inner_add_left, o, o', inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm t t', hz] at c
    push_cast at c
    have : 0 < ⟪t, t⟫ + ⟪t', t'⟫ - 2 := by linarith
    nlinarith
  obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
  · simp
  · simp

/-- A chain of products `1, 1, 0` does not occur among short vectors. -/
theorem no_path {x y z ω : E} {W r α β : ℝ} (hW : 0 < W) (ox : ⟪x, ω⟫ = 1) (oy : ⟪y, ω⟫ = 1)
    (oz : ⟪z, ω⟫ = 1) (w : ⟪ω, ω⟫ ≤ W) (hα : 0 < α)
    (hr : ((2 * α ^ 2 + β ^ 2) * r - 4 * α * β) * W ≤ (2 * α - β) ^ 2)
    (hx : ⟪x, x⟫ < r) (hy : ⟪y, y⟫ < r) (hz : ⟪z, z⟫ < r)
    (xy : ⟪x, y⟫ = 1) (yz : ⟪y, z⟫ = 1) : ⟪x, z⟫ ≠ 0 := by
  intro xz
  have c := cs (α • x - β • y + α • z) ω
  have e : ⟪α • x - β • y + α • z, α • x - β • y + α • z⟫
      = α ^ 2 * (⟪x, x⟫ + ⟪z, z⟫) + β ^ 2 * ⟪y, y⟫ - 4 * α * β := by
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm x y, real_inner_comm y z,
      real_inner_comm x z, xy, yz, xz]
    ring
  have o : ⟪α • x - β • y + α • z, ω⟫ = 2 * α - β := by
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, ox, oy, oz]; ring
  rw [o, e] at c
  have nn : 0 ≤ α ^ 2 * (⟪x, x⟫ + ⟪z, z⟫) + β ^ 2 * ⟪y, y⟫ - 4 * α * β := by
    rw [← e]; exact real_inner_self_nonneg
  have lt : α ^ 2 * (⟪x, x⟫ + ⟪z, z⟫) + β ^ 2 * ⟪y, y⟫ - 4 * α * β
      < (2 * α ^ 2 + β ^ 2) * r - 4 * α * β := by
    have : 0 < α ^ 2 := by positivity
    nlinarith [sq_nonneg β, mul_nonneg (sq_nonneg β) (sub_nonneg.mpr hy.le),
      mul_pos this (sub_pos.mpr hx), mul_pos this (sub_pos.mpr hz)]
  have := mul_le_mul_of_nonneg_left w nn
  have := mul_lt_mul_of_pos_right lt hW
  linarith

/-- At most `dim E` of the vectors are shorter than `√r`. -/
theorem low_card [FiniteDimensional ℝ E] (t : κ → E) (ω : E) {W r α β : ℝ} (L : Finset κ)
    (hW : 0 < W) (w : ⟪ω, ω⟫ ≤ W) (o : ∀ x ∈ L, ⟪t x, ω⟫ = 1)
    (int : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ∃ z : ℤ, ⟪t x, t y⟫ = z)
    (big : ∀ x ∈ L, 1 < ⟪t x, t x⟫) (lt : ∀ x ∈ L, ⟪t x, t x⟫ < r)
    (r2 : r ≤ 2) (neg : W * (2 * r - 2) ≤ 4) (hα : 0 < α)
    (hr : ((2 * α ^ 2 + β ^ 2) * r - 4 * α * β) * W ≤ (2 * α - β) ^ 2) :
    L.card ≤ finrank ℝ E := by
  have g : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ⟪t x, t y⟫ = 0 ∨ ⟪t x, t y⟫ = 1 := fun x hx y hy hne =>
    prod_cases hW (o x hx) (o y hy) w (int x hx y hy hne) r2 neg (big x hx) (big y hy) (lt x hx)
      (lt y hy)
  refine pathfree_card t L big g fun x hx y hy z hz _ _ xz p q => ?_
  exact (g x hx z hz xz).resolve_left
    (no_path hW (o x hx) (o y hy) (o z hz) w hα hr (lt x hx) (lt y hy) (lt z hz) p q)

theorem dep4 [FiniteDimensional ℝ E] (hE : finrank ℝ E ≤ 3) (v1 v2 v3 v4 : E) :
    ∃ c1 c2 c3 c4 : ℝ, c1 • v1 + c2 • v2 + c3 • v3 + c4 • v4 = 0
      ∧ ¬ (c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) := by
  have : ¬ LinearIndependent ℝ ![v1, v2, v3, v4] := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this; omega
  rw [Fintype.not_linearIndependent_iff] at this
  obtain ⟨c, hc, i, hi⟩ := this
  refine ⟨c 0, c 1, c 2, c 3, ?_, ?_⟩
  · simpa [Fin.sum_univ_four] using hc
  · rintro ⟨h0, h1, h2, h3⟩
    fin_cases i <;> simp_all

/-- In dimension `3` there are at most five vectors shorter than `√2`. -/
theorem planar_card [FiniteDimensional ℝ E] (hE : finrank ℝ E ≤ 3) (t : κ → E) (ω : E)
    (H : Finset κ) (w1 : 1 < ⟪ω, ω⟫) (w : ⟪ω, ω⟫ ≤ 2) (o : ∀ x ∈ H, ⟪t x, ω⟫ = 1)
    (int : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → ∃ z : ℤ, ⟪t x, t y⟫ = z)
    (big : ∀ x ∈ H, 1 < ⟪t x, t x⟫) (lt : ∀ x ∈ H, ⟪t x, t x⟫ < 2) : H.card ≤ 5 := by
  have g : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → ⟪t x, t y⟫ = 0 ∨ ⟪t x, t y⟫ = 1 := fun x hx y hy hne =>
    prod_cases (by norm_num : (0 : ℝ) < 2) (o x hx) (o y hy) w (int x hx y hy hne) le_rfl
      (by norm_num) (big x hx) (big y hy) (lt x hx) (lt y hy)
  by_cases h : ∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ ⟪t x, t y⟫ = 1
  · obtain ⟨x, hx, y, hy, hxy, gxy⟩ := h
    have three : ∀ z ∈ H, z ≠ x → z ≠ y → ⟪t z, t x⟫ = 1 → ⟪t z, t y⟫ = 1 → False := by
      intro z hz zx zy e1 e2
      obtain ⟨c1, c2, c3, c4, hc, hn⟩ := dep4 hE (t x) (t y) (t z) ω
      have q : ∀ v, ⟪c1 • t x + c2 • t y + c3 • t z + c4 • ω, v⟫ = 0 := by
        intro v; rw [hc, inner_zero_left]
      have q1 := q (t x)
      have q2 := q (t y)
      have q3 := q (t z)
      have q4 := q ω
      simp only [inner_add_left, real_inner_smul_left, o x hx, o y hy, o z hz, gxy, e1, e2,
        real_inner_comm (t x) (t y), real_inner_comm (t z) (t x), real_inner_comm (t z) (t y),
        real_inner_comm (t x) ω, real_inner_comm (t y) ω, real_inner_comm (t z) ω] at q1 q2 q3 q4
      have bx := big x hx
      have by' := big y hy
      have bz := big z hz
      set A := ⟪t x, t x⟫
      set B := ⟪t y, t y⟫
      set C := ⟪t z, t z⟫
      set W := ⟪ω, ω⟫
      have r1 : c1 = c4 * ((W - 1) / (A - 1)) := by
        rw [mul_div_assoc', eq_div_iff (by linarith)]; linear_combination q1 - q4
      have r2 : c2 = c4 * ((W - 1) / (B - 1)) := by
        rw [mul_div_assoc', eq_div_iff (by linarith)]; linear_combination q2 - q4
      have r3 : c3 = c4 * ((W - 1) / (C - 1)) := by
        rw [mul_div_assoc', eq_div_iff (by linarith)]; linear_combination q3 - q4
      have p1 : 0 < (W - 1) / (A - 1) := div_pos (by linarith) (by linarith)
      have p2 : 0 < (W - 1) / (B - 1) := div_pos (by linarith) (by linarith)
      have p3 : 0 < (W - 1) / (C - 1) := div_pos (by linarith) (by linarith)
      have z4 : c4 = 0 := by
        have : c4 * ((W - 1) / (A - 1) + (W - 1) / (B - 1) + (W - 1) / (C - 1) + W) = 0 := by
          linear_combination q4 - r1 - r2 - r3
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · linarith
      exact hn ⟨by rw [r1, z4, zero_mul], by rw [r2, z4, zero_mul], by rw [r3, z4, zero_mul], z4⟩
    have inj : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ⟪t u, t x⟫ = ⟪t v, t x⟫ → ⟪t u, t y⟫ = ⟪t v, t y⟫ →
        False := by
      intro u hu v hv huv e1 e2
      obtain ⟨c1, c2, c3, c4, hc, hn⟩ := dep4 hE (t x) (t y) ω (t u - t v)
      have dne : t u - t v ≠ 0 := by
        intro h
        have h := sub_eq_zero.mp h
        obtain ⟨k, hk⟩ := int u hu v hv huv
        have a := big u hu
        have b := lt u hu
        rw [← h] at hk
        rw [hk] at a b
        have a' : 1 < k := by exact_mod_cast a
        have b' : k < 2 := by exact_mod_cast b
        omega
      have dp : ⟪t u - t v, t u - t v⟫ ≠ 0 := inner_self_ne_zero.mpr dne
      have d1 : ⟪t u - t v, t x⟫ = 0 := by rw [inner_sub_left, e1, sub_self]
      have d2 : ⟪t u - t v, t y⟫ = 0 := by rw [inner_sub_left, e2, sub_self]
      have d3 : ⟪t u - t v, ω⟫ = 0 := by rw [inner_sub_left, o u hu, o v hv, sub_self]
      set d := t u - t v
      have q : ∀ v, ⟪c1 • t x + c2 • t y + c3 • ω + c4 • d, v⟫ = 0 := by
        intro v; rw [hc, inner_zero_left]
      have q1 := q (t x)
      have q2 := q (t y)
      have q3 := q ω
      have q4 := q d
      simp only [inner_add_left, real_inner_smul_left, o x hx, o y hy, gxy, d1, d2, d3,
        real_inner_comm (t x) (t y), real_inner_comm (t x) ω, real_inner_comm (t y) ω,
        real_inner_comm d (t x), real_inner_comm d (t y), real_inner_comm d ω] at q1 q2 q3 q4
      have z4 : c4 = 0 := by
        rcases mul_eq_zero.mp (show c4 * ⟪d, d⟫ = 0 by linarith) with h | h
        · exact h
        · exact absurd h dp
      have bx := big x hx
      have by' := big y hy
      set A := ⟪t x, t x⟫
      set B := ⟪t y, t y⟫
      set W := ⟪ω, ω⟫
      have r1 : c1 = c3 * ((W - 1) / (A - 1)) := by
        rw [mul_div_assoc', eq_div_iff (by linarith)]; linear_combination q1 - q3
      have r2 : c2 = c3 * ((W - 1) / (B - 1)) := by
        rw [mul_div_assoc', eq_div_iff (by linarith)]; linear_combination q2 - q3
      have p1 : 0 < (W - 1) / (A - 1) := div_pos (by linarith) (by linarith)
      have p2 : 0 < (W - 1) / (B - 1) := div_pos (by linarith) (by linarith)
      have z3 : c3 = 0 := by
        have : c3 * ((W - 1) / (A - 1) + (W - 1) / (B - 1) + W) = 0 := by
          linear_combination q3 - r1 - r2
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · linarith
      exact hn ⟨by rw [r1, z3, zero_mul], by rw [r2, z3, zero_mul], z3, z4⟩
    let f : κ → ℝ × ℝ := fun z => (⟪t z, t x⟫, ⟪t z, t y⟫)
    have maps : ∀ z ∈ (H.erase x).erase y, f z ∈ ({(0, 0), (0, 1), (1, 0)} : Finset (ℝ × ℝ)) := by
      intro z hz
      obtain ⟨zy, hz⟩ := mem_erase.mp hz
      obtain ⟨zx, hz⟩ := mem_erase.mp hz
      rcases g z hz x hx zx with e1 | e1 <;> rcases g z hz y hy zy with e2 | e2
      · simp [f, e1, e2]
      · simp [f, e1, e2]
      · simp [f, e1, e2]
      · exact (three z hz zx zy e1 e2).elim
    have inj' : Set.InjOn f ((H.erase x).erase y : Finset κ) := by
      intro u hu v hv e
      by_contra hne
      have hu := mem_of_mem_erase (mem_of_mem_erase (mem_coe.mp hu))
      have hv := mem_of_mem_erase (mem_of_mem_erase (mem_coe.mp hv))
      exact inj u hu v hv hne (congrArg Prod.fst e) (congrArg Prod.snd e)
    have := card_le_card_of_injOn f maps inj'
    have := this.trans card_le_three
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx] at this
    omega
  · have g0 : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → ⟪t x, t y⟫ ≠ 1 := fun x hx y hy hne e =>
      h ⟨x, hx, y, hy, hne, e⟩
    have := pathfree_card t H big g fun x hx y hy z hz hxy _ _ e _ => absurd e (g0 x hx y hy hxy)
    omega

end PVGEight
