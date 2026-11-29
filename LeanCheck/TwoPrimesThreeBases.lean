import LeanCheck.TwoPrimesDigits

/-!
# Three pairwise coprime bases at the ratio `3/2`

For `Y ≥ 2 log p_i` let `n_i`, `m_i` be the integer parts of `Y / log p_i` and `3 Y / (2 log p_i)`,
`P_i = p_i ^ n_i` and `e_i = m_i + 1 - n_i`.

* `empty_iff`: the window `(Y, 3Y/2]` is empty for `ξ` exactly when, in each base, `ξ` minus its
  truncation after `n_i` places is less than `p_i ^ (-(m_i + 1))`.
* `small_relation_iff`: there is `ξ` with an empty window and truncations not all equal exactly
  when there is `M ≠ 0` in `ℤ^3` with `M_0 P_0 + M_1 P_1 + M_2 P_2 = 0` and
  `-P_j / p_i ^ e_i < M_k < P_i / p_j ^ e_j` for `(i, j) = (k+1, k+2)`.
* `relation_of_empty`: in that case `M_k = (β_i - β_j) P_i P_j` for the truncations `β`.
-/

namespace TwoPrimesThreeBases

open Finset Real TwoPrimesDigits

/-- The window `(Y, Z]` of positions is empty in the base `l`: every place `k` in it has
`a_k = a_(k+1) = 0`. -/
def Empty (l : ℕ) (ξ Y Z : ℝ) : Prop :=
  ∀ k : ℕ, Y < (k : ℝ) * log l → (k : ℝ) * log l ≤ Z → digit l ξ k = 0 ∧ digit l ξ (k + 1) = 0

/-- The last place before `Y`. -/
noncomputable def nn (l : ℕ) (Y : ℝ) : ℕ := ⌊Y / log l⌋₊

/-- The last place before `3Y/2`. -/
noncomputable def mm (l : ℕ) (Y : ℝ) : ℕ := ⌊3 * Y / 2 / log l⌋₊

lemma nn_lt_mm {l : ℕ} (hl : 2 ≤ l) {Y : ℝ} (hY : 2 * log l ≤ Y) : nn l Y < mm l Y := by
  have hL : 0 < log (l : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < l))
  have h2 : 2 ≤ Y / log l := by rw [le_div_iff₀ hL]; exact hY
  have h0 : 0 ≤ Y / log l := by linarith
  have h1 : (nn l Y : ℝ) ≤ Y / log l := Nat.floor_le h0
  have e : 3 * Y / 2 / log (l : ℝ) = Y / log l + Y / log l / 2 := by ring
  have h3 : nn l Y + 1 ≤ mm l Y := by
    refine Nat.le_floor ?_
    push_cast
    rw [e]
    linarith
  omega

lemma mem_window {l k : ℕ} (hl : 2 ≤ l) {Y : ℝ} (hY : 0 ≤ Y) :
    (Y < (k : ℝ) * log l ∧ (k : ℝ) * log l ≤ 3 * Y / 2) ↔ nn l Y < k ∧ k ≤ mm l Y := by
  have hL : 0 < log (l : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < l))
  refine and_congr ?_ ?_
  · rw [nn, Nat.floor_lt (div_nonneg hY hL.le), div_lt_iff₀ hL]
  · rw [mm, Nat.le_floor_iff (div_nonneg (by linarith) hL.le), le_div_iff₀ hL]

/-- The floors multiply exactly as long as the fractional part is small. -/
lemma floor_shift (l : ℕ) (ξ : ℝ) (n d : ℕ) :
    ⌊ξ * (l : ℝ) ^ (n + d)⌋
      = (l : ℤ) ^ d * ⌊ξ * (l : ℝ) ^ n⌋ + ⌊(l : ℝ) ^ d * Int.fract (ξ * (l : ℝ) ^ n)⌋ := by
  have e : ξ * (l : ℝ) ^ (n + d)
      = (l : ℝ) ^ d * Int.fract (ξ * (l : ℝ) ^ n)
        + (((l : ℤ) ^ d * ⌊ξ * (l : ℝ) ^ n⌋ : ℤ) : ℝ) := by
    have h := Int.floor_add_fract (ξ * (l : ℝ) ^ n)
    push_cast
    rw [pow_add]
    linear_combination (-((l : ℝ) ^ d)) * h
  rw [e, Int.floor_add_intCast, add_comm]

lemma floor_shift_zero {l : ℕ} (ξ : ℝ) (n d : ℕ)
    (h : (l : ℝ) ^ d * Int.fract (ξ * (l : ℝ) ^ n) < 1) :
    ⌊ξ * (l : ℝ) ^ (n + d)⌋ = (l : ℤ) ^ d * ⌊ξ * (l : ℝ) ^ n⌋ := by
  have h0 : ⌊(l : ℝ) ^ d * Int.fract (ξ * (l : ℝ) ^ n)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    exact ⟨mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Int.fract_nonneg _), h⟩
  rw [floor_shift, h0, add_zero]

/-- Digits vanish at the places `n+1, ..., n+e` exactly when `l^e` times the fractional part is
less than one. -/
lemma digits_zero_iff {l : ℕ} (hl : 2 ≤ l) (ξ : ℝ) (n e : ℕ) :
    (∀ k, n < k → k ≤ n + e → digit l ξ k = 0) ↔
      (l : ℝ) ^ e * Int.fract (ξ * (l : ℝ) ^ n) < 1 := by
  constructor
  · intro h
    have key : ∀ d, d ≤ e → ⌊ξ * (l : ℝ) ^ (n + d)⌋ = (l : ℤ) ^ d * ⌊ξ * (l : ℝ) ^ n⌋ := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := h (n + d + 1) (by omega) (by omega)
        unfold digit at h1
        rw [Nat.add_sub_cancel, sub_eq_zero] at h1
        rw [show n + (d + 1) = n + d + 1 by omega, h1, ih (by omega), pow_succ]
        ring
    have h1 := key e le_rfl
    rw [floor_shift] at h1
    have h2 : ⌊(l : ℝ) ^ e * Int.fract (ξ * (l : ℝ) ^ n)⌋ = 0 := by omega
    exact (Int.floor_eq_zero_iff.mp h2).2
  · intro h k hk hke
    obtain ⟨d, rfl⟩ : ∃ d, k = n + (d + 1) := ⟨k - n - 1, by omega⟩
    have mono : ∀ d', d' ≤ e → (l : ℝ) ^ d' * Int.fract (ξ * (l : ℝ) ^ n) < 1 := by
      intro d' hd'
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (Int.fract_nonneg _)) h
      exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ l)) hd'
    unfold digit
    rw [show n + (d + 1) - 1 = n + d by omega,
      floor_shift_zero ξ n (d + 1) (mono _ (by omega)),
      floor_shift_zero ξ n d (mono _ (by omega)), pow_succ]
    ring

/-- The window `(Y, 3Y/2]` is empty exactly when `ξ` is close to its truncation. -/
theorem empty_iff {l : ℕ} (hl : 2 ≤ l) (ξ : ℝ) {Y : ℝ} (hY : 2 * log l ≤ Y) :
    Empty l ξ Y (3 * Y / 2) ↔
      ξ - (alphaNZ l ξ (nn l Y) : ℝ) < 1 / (l : ℝ) ^ (mm l Y + 1) := by
  have hL : 0 < log (l : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < l))
  have hY0 : 0 ≤ Y := le_trans (mul_nonneg zero_le_two hL.le) hY
  have hnm := nn_lt_mm hl hY
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  set n := nn l Y with hn
  set m := mm l Y with hm
  set e := m + 1 - n with he
  have hne : n + e = m + 1 := by omega
  have h1 : Empty l ξ Y (3 * Y / 2) ↔ ∀ k, n < k → k ≤ n + e → digit l ξ k = 0 := by
    constructor
    · intro h k hk hke
      by_cases hkm : k ≤ m
      · have hw := (mem_window (k := k) hl hY0).mpr ⟨hk, hkm⟩
        exact (h k hw.1 hw.2).1
      · have hw := (mem_window (k := m) hl hY0).mpr ⟨hnm, le_rfl⟩
        have hk1 : k = m + 1 := by omega
        rw [hk1]
        exact (h m hw.1 hw.2).2
    · intro h k a b
      obtain ⟨c, d⟩ := (mem_window (k := k) hl hY0).mp ⟨a, b⟩
      exact ⟨h k c (by omega), h (k + 1) (by omega) (by omega)⟩
  rw [h1, digits_zero_iff hl]
  have hpn : (0 : ℝ) < (l : ℝ) ^ n := pow_pos hl0 _
  have hpe : (0 : ℝ) < (l : ℝ) ^ e := pow_pos hl0 _
  have htr := trunc_error hl ξ n
  have e1 : ξ - (alphaNZ l ξ n : ℝ) = Int.fract (ξ * (l : ℝ) ^ n) / (l : ℝ) ^ n := by
    rw [← htr]
    rfl
  have e2 : (l : ℝ) ^ (m + 1) = (l : ℝ) ^ e * (l : ℝ) ^ n := by
    rw [← pow_add]; congr 1; omega
  rw [e1, e2, div_lt_div_iff₀ hpn (mul_pos hpe hpn), one_mul, ← mul_assoc,
    mul_lt_iff_lt_one_left hpn, mul_comm]

/-! ## The three bases -/

section Three

variable (p : Fin 3 → ℕ) (Y : ℝ)

/-- `P_i = p_i ^ n_i`. -/
noncomputable def PP (i : Fin 3) : ℕ := p i ^ nn (p i) Y

/-- `e_i = m_i + 1 - n_i`. -/
noncomputable def ee (i : Fin 3) : ℕ := mm (p i) Y + 1 - nn (p i) Y

/-- The conditions on the vector `M`. -/
def Small (M : Fin 3 → ℤ) : Prop :=
  ∑ k, M k * (PP p Y k : ℤ) = 0 ∧
    ∀ k : Fin 3, -((PP p Y (k + 2) : ℝ) / (p (k + 1) : ℝ) ^ (ee p Y (k + 1))) < (M k : ℝ) ∧
      (M k : ℝ) < (PP p Y (k + 1) : ℝ) / (p (k + 2) : ℝ) ^ (ee p Y (k + 2))

variable {p Y}

lemma three_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by omega

/-- `P_i / p_i ^ (m_i + 1) = p_i ^ (-e_i)`. -/
lemma ratio (hp : ∀ i, 2 ≤ p i) (hY : ∀ i, 2 * log (p i) ≤ Y) (i : Fin 3) :
    (PP p Y i : ℝ) / (p i : ℝ) ^ (mm (p i) Y + 1) = 1 / (p i : ℝ) ^ (ee p Y i) := by
  have hnm := nn_lt_mm (hp i) (hY i)
  have hl0 : (0 : ℝ) < p i := by exact_mod_cast (by have := hp i; omega : 0 < p i)
  have e : (p i : ℝ) ^ (mm (p i) Y + 1) = (p i : ℝ) ^ (ee p Y i) * (p i : ℝ) ^ (nn (p i) Y) := by
    rw [← pow_add]; congr 1; unfold ee; omega
  rw [PP, e, Nat.cast_pow, div_eq_div_iff
    (mul_pos (pow_pos hl0 _) (pow_pos hl0 _)).ne' (pow_pos hl0 _).ne']
  ring

/-- From an empty window to the small relation, with `M_k = (β_i - β_j) P_i P_j`. -/
theorem relation_of_empty (hp : ∀ i, 2 ≤ p i) (hY : ∀ i, 2 * log (p i) ≤ Y) {ξ : ℝ}
    (h : ∀ i, Empty (p i) ξ Y (3 * Y / 2)) :
    ∃ M : Fin 3 → ℤ, Small p Y M ∧ ∀ k : Fin 3,
      (M k : ℚ) = (alphaNZ (p (k + 1)) ξ (nn (p (k + 1)) Y)
          - alphaNZ (p (k + 2)) ξ (nn (p (k + 2)) Y))
        * (PP p Y (k + 1) : ℚ) * (PP p Y (k + 2) : ℚ) := by
  have hp0 : ∀ i, (0 : ℝ) < p i := fun i => by
    exact_mod_cast (by have := hp i; omega : 0 < p i)
  set a : Fin 3 → ℤ := fun i => ⌊ξ * (p i : ℝ) ^ (nn (p i) Y)⌋ with ha
  set M : Fin 3 → ℤ := fun k => a (k + 1) * (PP p Y (k + 2) : ℤ) - a (k + 2) * (PP p Y (k + 1) : ℤ)
    with hM
  have hPq : ∀ i, (PP p Y i : ℚ) ≠ 0 := fun i => by
    have : 0 < PP p Y i := pow_pos (by have := hp i; omega) _
    exact_mod_cast this.ne'
  have hPr : ∀ i, (0 : ℝ) < (PP p Y i : ℝ) := fun i => by
    have : 0 < PP p Y i := pow_pos (by have := hp i; omega) _
    exact_mod_cast this
  have halpha : ∀ i, alphaNZ (p i) ξ (nn (p i) Y) = (a i : ℚ) / (PP p Y i : ℚ) := by
    intro i
    simp only [alphaNZ, ha, PP, Nat.cast_pow]
  have hMq : ∀ k : Fin 3, (M k : ℚ) = (alphaNZ (p (k + 1)) ξ (nn (p (k + 1)) Y)
          - alphaNZ (p (k + 2)) ξ (nn (p (k + 2)) Y))
        * (PP p Y (k + 1) : ℚ) * (PP p Y (k + 2) : ℚ) := by
    intro k
    rw [halpha, halpha]
    simp only [hM]
    push_cast
    have h1 := hPq (k + 1)
    have h2 := hPq (k + 2)
    field_simp
  refine ⟨M, ⟨?_, ?_⟩, hMq⟩
  · rw [Fin.sum_univ_three]
    simp only [hM]
    rw [show (0 : Fin 3) + 1 = 1 by decide, show (0 : Fin 3) + 2 = 2 by decide,
      show (1 : Fin 3) + 1 = 2 by decide, show (1 : Fin 3) + 2 = 0 by decide,
      show (2 : Fin 3) + 1 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide]
    ring
  · intro k
    set β : Fin 3 → ℝ := fun i => (a i : ℝ) / (PP p Y i : ℝ) with hβ
    have hβα : ∀ i, (alphaNZ (p i) ξ (nn (p i) Y) : ℝ) = β i := by
      intro i
      rw [halpha]
      push_cast
      rfl
    have low : ∀ i, β i ≤ ξ := by
      intro i
      have hf := Int.floor_le (ξ * (p i : ℝ) ^ (nn (p i) Y))
      simp only [hβ]
      rw [div_le_iff₀ (hPr i)]
      simp only [PP, Nat.cast_pow]
      exact hf
    have high : ∀ i, ξ < β i + 1 / (p i : ℝ) ^ (mm (p i) Y + 1) := by
      intro i
      have h1 := (empty_iff (hp i) ξ (hY i)).mp (h i)
      rw [hβα] at h1
      linarith
    have hMr : (M k : ℝ) = (β (k + 1) - β (k + 2))
        * (PP p Y (k + 1) : ℝ) * (PP p Y (k + 2) : ℝ) := by
      have h1 := congrArg (fun q : ℚ => (q : ℝ)) (hMq k)
      simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_intCast, Rat.cast_natCast] at h1
      rw [h1, hβα, hβα]
    have hPP : (0 : ℝ) < (PP p Y (k + 1) : ℝ) * (PP p Y (k + 2) : ℝ) := mul_pos (hPr _) (hPr _)
    have d1 : -(1 / (p (k + 1) : ℝ) ^ (mm (p (k + 1)) Y + 1)) < β (k + 1) - β (k + 2) := by
      have := low (k + 2)
      have := high (k + 1)
      linarith
    have d2 : β (k + 1) - β (k + 2) < 1 / (p (k + 2) : ℝ) ^ (mm (p (k + 2)) Y + 1) := by
      have := low (k + 1)
      have := high (k + 2)
      linarith
    constructor
    · have e : (PP p Y (k + 2) : ℝ) / (p (k + 1) : ℝ) ^ (ee p Y (k + 1))
          = 1 / (p (k + 1) : ℝ) ^ (mm (p (k + 1)) Y + 1)
            * ((PP p Y (k + 1) : ℝ) * (PP p Y (k + 2) : ℝ)) := by
        rw [div_eq_mul_one_div, ← ratio hp hY]
        ring
      rw [e, hMr, mul_assoc, ← neg_mul]
      exact mul_lt_mul_of_pos_right d1 hPP
    · have e : (PP p Y (k + 1) : ℝ) / (p (k + 2) : ℝ) ^ (ee p Y (k + 2))
          = 1 / (p (k + 2) : ℝ) ^ (mm (p (k + 2)) Y + 1)
            * ((PP p Y (k + 1) : ℝ) * (PP p Y (k + 2) : ℝ)) := by
        rw [div_eq_mul_one_div, ← ratio hp hY]
        ring
      rw [e, hMr, mul_assoc]
      exact mul_lt_mul_of_pos_right d2 hPP

/-- **An empty window with unequal truncations exists exactly when a small relation does.** -/
theorem small_relation_iff (hp : ∀ i, 2 ≤ p i) (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (hY : ∀ i, 2 * log (p i) ≤ Y) :
    (∃ ξ : ℝ, (∀ i, Empty (p i) ξ Y (3 * Y / 2)) ∧
        ¬ ∀ i j, alphaNZ (p i) ξ (nn (p i) Y) = alphaNZ (p j) ξ (nn (p j) Y)) ↔
      ∃ M : Fin 3 → ℤ, M ≠ 0 ∧ Small p Y M := by
  have hPpos : ∀ i, 0 < PP p Y i := fun i => pow_pos (by have := hp i; omega) _
  have hPr : ∀ i, (0 : ℝ) < (PP p Y i : ℝ) := fun i => by exact_mod_cast hPpos i
  have hPq : ∀ i, (PP p Y i : ℚ) ≠ 0 := fun i => by exact_mod_cast (hPpos i).ne'
  constructor
  · rintro ⟨ξ, h, hne⟩
    obtain ⟨M, hS, hM⟩ := relation_of_empty hp hY h
    refine ⟨M, fun h0 => hne ?_, hS⟩
    set α : Fin 3 → ℚ := fun i => alphaNZ (p i) ξ (nn (p i) Y) with hα
    have heq : ∀ k : Fin 3, α (k + 1) = α (k + 2) := by
      intro k
      have h1 := hM k
      rw [h0, Pi.zero_apply, Int.cast_zero] at h1
      have h2 := (mul_eq_zero.mp (h1.symm)).resolve_right (hPq _)
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (hPq _))
    have e0 : α 1 = α 2 := heq 0
    have e1 : α 2 = α 0 := heq 1
    intro i j
    change α i = α j
    rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases j with rfl | rfl | rfl <;>
      simp only [e0, e1]
  · rintro ⟨M, hM0, hrel, hbd⟩
    have hcop : ∀ i j, i ≠ j → IsCoprime (PP p Y i : ℤ) (PP p Y j : ℤ) := fun i j hij =>
      Nat.Coprime.isCoprime (Nat.Coprime.pow _ _ (hco i j hij))
    obtain ⟨u, v, huv⟩ := hcop 0 1 (by decide)
    rw [Fin.sum_univ_three] at hrel
    set P0 : ℤ := (PP p Y 0 : ℤ) with hP0
    set P1 : ℤ := (PP p Y 1 : ℤ) with hP1
    set P2 : ℤ := (PP p Y 2 : ℤ) with hP2
    set a0 : ℤ := M 2 * v with ha0
    set a1 : ℤ := -(M 2 * u) with ha1
    have h01 : a0 * P1 - a1 * P0 = M 2 := by
      rw [ha0, ha1]
      linear_combination (M 2) * huv
    have hdvd : P0 ∣ M 1 + a0 * P2 := by
      have h1 : P0 ∣ (M 1 + a0 * P2) * P1 := by
        refine ⟨a1 * P2 - M 0, ?_⟩
        linear_combination hrel + P2 * h01
      exact (hcop 0 1 (by decide)).dvd_of_dvd_mul_right h1
    obtain ⟨a2, ha2⟩ := hdvd
    have h20 : a2 * P0 - a0 * P2 = M 1 := by
      linear_combination -ha2
    have h12 : a1 * P2 - a2 * P1 = M 0 := by
      have hP00 : P0 ≠ 0 := by
        rw [hP0]; exact_mod_cast (hPpos 0).ne'
      refine mul_right_cancel₀ hP00 ?_
      linear_combination (-P2) * h01 - P1 * h20 - hrel
    set a : Fin 3 → ℤ := ![a0, a1, a2] with ha
    set β : Fin 3 → ℝ := fun i => (a i : ℝ) / (PP p Y i : ℝ) with hβ
    have hdiff : ∀ k : Fin 3, (β (k + 1) - β (k + 2))
        * ((PP p Y (k + 1) : ℝ) * (PP p Y (k + 2) : ℝ)) = (M k : ℝ) := by
      intro k
      have key : a (k + 1) * (PP p Y (k + 2) : ℤ) - a (k + 2) * (PP p Y (k + 1) : ℤ) = M k := by
        rcases three_cases k with rfl | rfl | rfl
        · rw [show (0 : Fin 3) + 1 = 1 by decide, show (0 : Fin 3) + 2 = 2 by decide]
          exact h12
        · rw [show (1 : Fin 3) + 1 = 2 by decide, show (1 : Fin 3) + 2 = 0 by decide]
          exact h20
        · rw [show (2 : Fin 3) + 1 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide]
          exact h01
      have h1 := congrArg (fun z : ℤ => (z : ℝ)) key
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at h1
      rw [← h1]
      simp only [hβ]
      have e1 := (hPr (k + 1)).ne'
      have e2 := (hPr (k + 2)).ne'
      field_simp
    have hside : ∀ k : Fin 3,
        -(1 / (p (k + 1) : ℝ) ^ (mm (p (k + 1)) Y + 1)) < β (k + 1) - β (k + 2) ∧
        β (k + 1) - β (k + 2) < 1 / (p (k + 2) : ℝ) ^ (mm (p (k + 2)) Y + 1) := by
      intro k
      have hPP : (0 : ℝ) < (PP p Y (k + 1) : ℝ) * (PP p Y (k + 2) : ℝ) := mul_pos (hPr _) (hPr _)
      obtain ⟨b1, b2⟩ := hbd k
      rw [← hdiff k] at b1 b2
      constructor
      · have e : (PP p Y (k + 2) : ℝ) / (p (k + 1) : ℝ) ^ (ee p Y (k + 1))
            = 1 / (p (k + 1) : ℝ) ^ (mm (p (k + 1)) Y + 1)
              * ((PP p Y (k + 1) : ℝ) * (PP p Y (k + 2) : ℝ)) := by
          rw [div_eq_mul_one_div, ← ratio hp hY]
          ring
        rw [e, ← neg_mul] at b1
        exact lt_of_mul_lt_mul_right b1 hPP.le
      · have e : (PP p Y (k + 1) : ℝ) / (p (k + 2) : ℝ) ^ (ee p Y (k + 2))
            = 1 / (p (k + 2) : ℝ) ^ (mm (p (k + 2)) Y + 1)
              * ((PP p Y (k + 1) : ℝ) * (PP p Y (k + 2) : ℝ)) := by
          rw [div_eq_mul_one_div, ← ratio hp hY]
          ring
        rw [e] at b2
        exact lt_of_mul_lt_mul_right b2 hPP.le
    have hh : ∀ i : Fin 3, (0 : ℝ) < 1 / (p i : ℝ) ^ (mm (p i) Y + 1) := fun i => by
      have : (0 : ℝ) < p i := by exact_mod_cast (by have := hp i; omega : 0 < p i)
      exact div_pos one_pos (pow_pos this _)
    have hmeet : ∀ i j : Fin 3, β j - β i < 1 / (p i : ℝ) ^ (mm (p i) Y + 1) := by
      have c0 := hside 0
      have c1 := hside 1
      have c2 := hside 2
      rw [show (0 : Fin 3) + 1 = 1 by decide, show (0 : Fin 3) + 2 = 2 by decide] at c0
      rw [show (1 : Fin 3) + 1 = 2 by decide, show (1 : Fin 3) + 2 = 0 by decide] at c1
      rw [show (2 : Fin 3) + 1 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide] at c2
      intro i j
      have := hh i
      rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases j with rfl | rfl | rfl <;>
        linarith [c0.1, c0.2, c1.1, c1.2, c2.1, c2.2]
    obtain ⟨j0, _, hmax⟩ := exists_max_image univ β univ_nonempty
    set ξ := β j0 with hξ
    have hlow : ∀ i, β i ≤ ξ := fun i => hmax i (mem_univ i)
    have hhigh : ∀ i, ξ < β i + 1 / (p i : ℝ) ^ (mm (p i) Y + 1) := fun i => by
      have := hmeet i j0
      linarith
    have htr : ∀ i, alphaNZ (p i) ξ (nn (p i) Y) = (a i : ℚ) / (PP p Y i : ℚ) := by
      intro i
      have hfl : ⌊ξ * (p i : ℝ) ^ (nn (p i) Y)⌋ = a i := by
        have hPc : (PP p Y i : ℝ) = (p i : ℝ) ^ (nn (p i) Y) := by
          rw [PP, Nat.cast_pow]
        rw [Int.floor_eq_iff, ← hPc]
        have hβP : β i * (PP p Y i : ℝ) = a i := by
          simp only [hβ]
          rw [div_mul_cancel₀ _ (hPr i).ne']
        constructor
        · rw [← hβP]
          exact mul_le_mul_of_nonneg_right (hlow i) (hPr i).le
        · have h1 := mul_lt_mul_of_pos_right (hhigh i) (hPr i)
          rw [add_mul, hβP] at h1
          have h2 : 1 / (p i : ℝ) ^ (mm (p i) Y + 1) * (PP p Y i : ℝ) ≤ 1 := by
            rw [one_div_mul_eq_div, div_le_one (pow_pos (by
              exact_mod_cast (by have := hp i; omega : 0 < p i)) _), hPc]
            refine pow_le_pow_right₀ (by exact_mod_cast (by have := hp i; omega : 1 ≤ p i)) ?_
            have := nn_lt_mm (hp i) (hY i)
            omega
          linarith
      simp only [alphaNZ, hfl, PP, Nat.cast_pow]
    have hreal : ∀ i, (alphaNZ (p i) ξ (nn (p i) Y) : ℝ) = β i := by
      intro i
      rw [htr]
      push_cast
      rfl
    refine ⟨ξ, fun i => ?_, fun hall => hM0 (funext (fun k => ?_))⟩
    · rw [empty_iff (hp i) ξ (hY i), hreal]
      linarith [hhigh i]
    · have h1 : β (k + 1) = β (k + 2) := by
        rw [← hreal, ← hreal, hall (k + 1) (k + 2)]
      have h2 := hdiff k
      rw [h1, sub_self, zero_mul] at h2
      rw [Pi.zero_apply]
      exact_mod_cast h2.symm

end Three

end TwoPrimesThreeBases
